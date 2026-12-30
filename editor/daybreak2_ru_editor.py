#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Daybreak 2 RU Editor v2.0 — профессиональный редактор текста русификатора для
The Legend of Heroes: Trails through Daybreak II (NISA/PH3 PC).

Возможности:
  1. Прямое чтение и безопасная перепаковка архива PH3ARCV v1200 (RU_MOD.p3a)
     + редактирование multilanguage/*.yaml (с автоматическим созданием .bak).
  2. Сравнение с оригинальным английским: подключение оригинальной папки игры
     (автоматический индекс всех *.p3a и message_en_backup.yaml) с точным
     сопоставлением строк по функциям (#scp), ячейкам (#TBL) и ключам (YAML).
  3. Проверка по глоссарию имён и терминов: менеджер глоссария, автоимпорт имён
     из t_name.tbl, подсветка и вставка терминов в 1 клик, проверка всего
     русификатора на несоответствия и массовое исправление.
  4. Хронологические вкладки:
     - «Сюжет по главам»: автоматическая раскладка сцен (EV_*, QS*, CN*, SB*)
       по главам и хронологии игры с описаниями из t_evtable.tbl и порядком
       реплик строго по выполнению скрипта.
     - «Диалоги с NPC (хронология)»: все диалоги TK_* с разбивкой по локациям
       (названия из t_place.tbl) и персонажам в хронологическом порядке.
     - «Все файлы (P3A / YAML)»: полный доступ ко всем 513 .dat, 34 .tbl и .yaml.
  5. Удобства для редактора:
     - Игровой предпросмотр диалогового окна (переносы, цвета, контроль ширины).
     - Статус вычитки (✓ Проверено, Ctrl+D) и закладки (★, Ctrl+B) с прогрессом.
     - Умный типограф в 1 клик (Ctrl+T: кавычки «», тире —, лишние пробелы
       с полной защитой игровых тегов).
     - Фильтр непереведённых строк (с латиницей), глобальный поиск и замена
       (Ctrl+Shift+F), экспорт/импорт CSV (Excel) и JSON, автосохранение сессии.

Не требует сторонних библиотек (стандартный Python 3.9+ с tkinter).
Если установлен пакет `lz4`, он используется автоматически для ускорения.
"""

from __future__ import annotations

import bisect
import csv
import difflib
import io
import json
import os
import re
import shutil
import subprocess
import struct
import sys
import webbrowser
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

try:
    import lz4.block as _c_lz4_block  # type: ignore
except ImportError:
    _c_lz4_block = None


# =============================================================================
# 1. Низкоуровневые утилиты: xxHash64 и LZ4 Block (чистый Python + C-ускорение)
# =============================================================================

_XXH_P1 = 11400714785074694791
_XXH_P2 = 14029467366897019727
_XXH_P3 = 1609587929392839161
_XXH_P4 = 9650029242287828579
_XXH_P5 = 2870177450012600261
_U64_MASK = 0xFFFFFFFFFFFFFFFF


def xxhash64(data: bytes, seed: int = 0) -> int:
    """Точная реализация xxHash64 (совместима с PH3ARCV v1200)."""
    m = _U64_MASK
    p1, p2, p3, p4, p5 = _XXH_P1, _XXH_P2, _XXH_P3, _XXH_P4, _XXH_P5
    n = len(data)
    p = 0
    mv = memoryview(data)

    if n >= 32:
        v1 = (seed + p1 + p2) & m
        v2 = (seed + p2) & m
        v3 = seed & m
        v4 = (seed - p1) & m
        limit = n - 32
        unpack4q = struct.Struct("<4Q").unpack_from
        while p <= limit:
            k1, k2, k3, k4 = unpack4q(mv, p)
            x = (v1 + k1 * p2) & m
            v1 = (((x << 31) | (x >> 33)) & m) * p1 & m
            x = (v2 + k2 * p2) & m
            v2 = (((x << 31) | (x >> 33)) & m) * p1 & m
            x = (v3 + k3 * p2) & m
            v3 = (((x << 31) | (x >> 33)) & m) * p1 & m
            x = (v4 + k4 * p2) & m
            v4 = (((x << 31) | (x >> 33)) & m) * p1 & m
            p += 32

        h = (
            (((v1 << 1) | (v1 >> 63)) & m)
            + (((v2 << 7) | (v2 >> 57)) & m)
            + (((v3 << 12) | (v3 >> 52)) & m)
            + (((v4 << 18) | (v4 >> 46)) & m)
        ) & m
        for v in (v1, v2, v3, v4):
            x = (v * p2) & m
            v = ((((x << 31) | (x >> 33)) & m) * p1) & m
            h = ((h ^ v) * p1 + p4) & m
    else:
        h = (seed + p5) & m

    h = (h + n) & m
    while p + 8 <= n:
        k1 = struct.unpack_from("<Q", mv, p)[0]
        x = (k1 * p2) & m
        k1 = ((((x << 31) | (x >> 33)) & m) * p1) & m
        x = h ^ k1
        h = ((((x << 27) | (x >> 37)) & m) * p1 + p4) & m
        p += 8

    if p + 4 <= n:
        k1 = struct.unpack_from("<I", mv, p)[0]
        x = h ^ ((k1 * p1) & m)
        h = ((((x << 23) | (x >> 41)) & m) * p2 + p3) & m
        p += 4

    while p < n:
        x = h ^ ((data[p] * p5) & m)
        h = ((((x << 11) | (x >> 53)) & m) * p1) & m
        p += 1

    h = ((h ^ (h >> 33)) * p2) & m
    h = ((h ^ (h >> 29)) * p3) & m
    h = (h ^ (h >> 32)) & m
    return h


def lz4_decompress_block(src: bytes, uncompressed_size: int) -> bytes:
    """Распаковка блока LZ4 (C-библиотека если доступна, иначе чистый Python)."""
    if _c_lz4_block is not None:
        return _c_lz4_block.decompress(src, uncompressed_size=uncompressed_size)

    out = bytearray()
    i = 0
    n = len(src)
    while i < n:
        token = src[i]
        i += 1
        lit_len = token >> 4
        if lit_len == 15:
            while i < n:
                b = src[i]
                i += 1
                lit_len += b
                if b != 255:
                    break
        out.extend(src[i : i + lit_len])
        i += lit_len
        if i >= n:
            break
        offset = src[i] | (src[i + 1] << 8)
        i += 2
        match_len = (token & 0x0F) + 4
        if (token & 0x0F) == 15:
            while i < n:
                b = src[i]
                i += 1
                match_len += b
                if b != 255:
                    break
        start = len(out) - offset
        if offset >= match_len:
            out.extend(out[start : start + match_len])
        else:
            for j in range(match_len):
                out.append(out[start + j])
    return bytes(out)


def lz4_compress_block(src: bytes) -> bytes:
    """Сжатие блока LZ4 (полностью совместимо со стандартным LZ4 block)."""
    if _c_lz4_block is not None:
        return _c_lz4_block.compress(src, store_size=False)

    n = len(src)
    out = bytearray()
    if n == 0:
        return b""

    hash_log = 15
    hash_size = 1 << hash_log
    hash_shift = 32 - hash_log
    htable = [-1] * hash_size

    def _emit_literals(lit_start: int, lit_len: int, match_len_minus_4: int = -1) -> None:
        token_lit = lit_len if lit_len < 15 else 15
        if match_len_minus_4 < 0:
            out.append(token_lit << 4)
        else:
            token_mat = match_len_minus_4 if match_len_minus_4 < 15 else 15
            out.append((token_lit << 4) | token_mat)
        if lit_len >= 15:
            rem = lit_len - 15
            while rem >= 255:
                out.append(255)
                rem -= 255
            out.append(rem)
        if lit_len > 0:
            out.extend(src[lit_start : lit_start + lit_len])

    if n < 13:
        _emit_literals(0, n)
        return bytes(out)

    mflimit = n - 12
    match_limit = n - 5
    anchor = 0
    ip = 0
    unpack_u32 = struct.Struct("<I").unpack_from

    while ip <= mflimit:
        seq = unpack_u32(src, ip)[0]
        h = ((seq * 2654435761) & 0xFFFFFFFF) >> hash_shift
        ref = htable[h]
        htable[h] = ip

        if ref >= 0 and (ip - ref) <= 65535 and unpack_u32(src, ref)[0] == seq:
            ml = 4
            max_ml = match_limit - ip
            while ml < max_ml and src[ref + ml] == src[ip + ml]:
                ml += 1

            lit_len = ip - anchor
            ml_m4 = ml - 4
            _emit_literals(anchor, lit_len, ml_m4)
            offset = ip - ref
            out.append(offset & 0xFF)
            out.append((offset >> 8) & 0xFF)
            if ml_m4 >= 15:
                rem = ml_m4 - 15
                while rem >= 255:
                    out.append(255)
                    rem -= 255
                out.append(rem)

            ip += ml
            anchor = ip
            if ip <= mflimit:
                prev_ip = ip - 2
                if prev_ip > 0:
                    seq_p = unpack_u32(src, prev_ip)[0]
                    htable[((seq_p * 2654435761) & 0xFFFFFFFF) >> hash_shift] = prev_ip
        else:
            ip += 1

    _emit_literals(anchor, n - anchor)
    return bytes(out)


# =============================================================================
# 2. Работа с архивом PH3ARCV v1200 (RU_MOD.p3a и оригинальные *.p3a)
# =============================================================================

@dataclass
class P3AEntryMeta:
    name: str
    comp_type: int
    comp_size: int
    uncomp_size: int
    offset: int
    comp_hash: int
    uncomp_hash: int


def _find_steam_daybreak2_dir() -> Optional[Path]:
    """Пытается автоматически найти папку установленной Steam-версии Daybreak II (AppID 2668430)."""
    steam_roots: List[Path] = []
    # 1) Реестр Windows (если запущено на Windows)
    try:
        import winreg  # type: ignore
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, r"Software\Valve\Steam") as key:
            sp, _ = winreg.QueryValueEx(key, "SteamPath")
            if sp:
                steam_roots.append(Path(sp))
    except Exception:
        pass

    # 2) Типичные пути Steam
    for cand in [
        Path("C:/Program Files (x86)/Steam"),
        Path("C:/Program Files/Steam"),
        Path("D:/Steam"),
        Path("D:/SteamLibrary"),
        Path("E:/SteamLibrary"),
        Path("F:/SteamLibrary"),
        Path.home() / ".local/share/Steam",
        Path.home() / ".steam/steam",
    ]:
        if cand.is_dir() and cand not in steam_roots:
            steam_roots.append(cand)

    # Собираем все библиотеки из libraryfolders.vdf
    lib_dirs: List[Path] = []
    for sr in steam_roots:
        if sr not in lib_dirs:
            lib_dirs.append(sr)
        vdf = sr / "steamapps" / "libraryfolders.vdf"
        if vdf.is_file():
            try:
                txt = vdf.read_text(encoding="utf-8", errors="ignore")
                for m in re.finditer(r'"path"\s+"([^"]+)"', txt):
                    lp = Path(m.group(1).replace("\\\\", "/"))
                    if lp.is_dir() and lp not in lib_dirs:
                        lib_dirs.append(lp)
            except Exception:
                pass

    # Ищем appmanifest_2668430.acf или папку игры напрямую
    for lib in lib_dirs:
        sa = lib / "steamapps"
        acf = sa / "appmanifest_2668430.acf"
        if acf.is_file():
            try:
                txt = acf.read_text(encoding="utf-8", errors="ignore")
                m = re.search(r'"installdir"\s+"([^"]+)"', txt)
                if m:
                    gdir = sa / "common" / m.group(1)
                    if gdir.is_dir() and (gdir / "script_en.p3a").is_file():
                        return gdir
            except Exception:
                pass
        common = sa / "common"
        if common.is_dir():
            for d in common.iterdir():
                if d.is_dir() and "daybreak" in d.name.lower() and (d / "script_en.p3a").is_file():
                    return d
    return None


class ZstdMissingError(RuntimeError):
    """Возникает при чтении Zstd-сжатого Steam .p3a без установленного модуля zstandard."""


def _has_zstd_backend() -> bool:
    for modname in ("compression.zstd", "zstandard", "pyzstd"):
        try:
            __import__(modname)
            return True
        except ImportError:
            continue
    return False


def _zstd_decompress(cdata: bytes, dict_bytes: Optional[bytes] = None) -> bytes:
    """Распаковывает Zstd (comp_type=2) или ZstdDict (comp_type=3) через встроенный Python 3.14, zstandard или pyzstd."""
    # 1) Python 3.14+ stdlib compression.zstd
    try:
        from compression import zstd as _stdlib_zstd  # type: ignore
        if dict_bytes:
            zd = _stdlib_zstd.ZstdDict(dict_bytes)
            return _stdlib_zstd.decompress(cdata, zstd_dict=zd)
        return _stdlib_zstd.decompress(cdata)
    except ImportError:
        pass

    # 2) zstandard (pip install zstandard)
    try:
        import zstandard as _zstd  # type: ignore
        if dict_bytes:
            zd = _zstd.ZstdCompressionDict(dict_bytes)
            dctx = _zstd.ZstdDecompressor(dict_data=zd)
        else:
            dctx = _zstd.ZstdDecompressor()
        try:
            return dctx.decompress(cdata)
        except Exception:
            # На случай стриминговых фреймов без content size
            with dctx.stream_reader(io.BytesIO(cdata)) as reader:
                return reader.read()
    except ImportError:
        pass

    # 3) pyzstd (pip install pyzstd)
    try:
        import pyzstd as _pyzstd  # type: ignore
        if dict_bytes:
            zd = _pyzstd.ZstdDict(dict_bytes)
            return _pyzstd.decompress(cdata, zstd_dict=zd)
        return _pyzstd.decompress(cdata)
    except ImportError:
        pass

    raise ZstdMissingError(
        "Архив Steam сжат алгоритмом Zstd. Установите библиотеку: pip install zstandard"
    )


class P3AArchive:
    """Чтение и безопасная перепаковка архива PH3ARCV v1200."""

    MAGIC = b"PH3ARCV\x00"
    VERSION = 1200
    ENTRY_SIZE = 304

    def __init__(self, path: Path) -> None:
        self.path = Path(path)
        self.flags = 0
        self.version = self.VERSION
        self.ext1 = 16
        self.entry_size = self.ENTRY_SIZE
        self.zstd_dict: Optional[bytes] = None
        self.uses_zstd: bool = False
        self.entries: List[P3AEntryMeta] = []
        self.entry_map: Dict[str, P3AEntryMeta] = {}
        self._load_directory()

    def _load_directory(self) -> None:
        with open(self.path, "rb") as f:
            base_hdr = f.read(40)
            if len(base_hdr) < 40 or base_hdr[:8] != self.MAGIC:
                raise ValueError(f"Файл {self.path.name} не является корректным архивом PH3ARCV.")
            magic, flags, version, file_count, pad, h1, h2 = struct.unpack("<8sIIIIQQ", base_hdr)
            if 1200 <= version <= 1300:
                ext_raw = f.read(8)
                if len(ext_raw) < 8:
                    raise ValueError(f"Повреждённый заголовок P3A v{version} в {self.path.name}.")
                ext1, entry_size = struct.unpack("<II", ext_raw)
                if ext1 > 16:
                    f.seek(ext1 - 16, 1)
                if not (288 <= entry_size <= 512):
                    entry_size = 304
            elif version == 1100:
                ext1 = 0
                entry_size = 304
            else:
                raise ValueError(f"Неподдерживаемая версия P3A: {version} (поддерживаются 1100 и 1200).")

            self.flags = flags
            self.version = version
            self.ext1 = ext1
            self.entry_size = entry_size
            self.zstd_dict = None
            self.uses_zstd = False

            def _try_read_p3adict() -> bool:
                p0 = f.tell()
                hdr = f.read(20)
                if len(hdr) < 12 or hdr[:7] != b"P3ADICT":
                    f.seek(p0)
                    return False
                # Проверяем 4-байтовый размер (+12) vs 8-байтовый размер (+16) по магику Zstd-словаря 37 a4 30 ec
                if len(hdr) >= 20 and hdr[16:20] == b"\x37\xa4\x30\xec":
                    dsize = struct.unpack_from("<Q", hdr, 8)[0]
                    f.seek(p0 + 16)
                elif len(hdr) >= 16 and hdr[12:16] == b"\x37\xa4\x30\xec":
                    dsize = struct.unpack_from("<I", hdr, 8)[0]
                    f.seek(p0 + 12)
                else:
                    dsize = struct.unpack_from("<I", hdr, 8)[0]
                    f.seek(p0 + 12)
                if 0 < dsize < 64 * 1024 * 1024:
                    self.zstd_dict = f.read(dsize)
                    return True
                f.seek(p0)
                return False

            # В некоторых архивах PH3 расширенный блок P3ADICT идёт ДО таблицы записей
            _try_read_p3adict()

            self.entries.clear()
            self.entry_map.clear()
            for _ in range(file_count):
                raw = f.read(entry_size)
                if len(raw) < 304:
                    break
                name = raw[:256].split(b"\x00", 1)[0].decode("utf-8", errors="replace").replace("\\", "/")
                comp_type, comp_size, uncomp_size, offset, fh1, fh2 = struct.unpack_from(
                    "<6Q", raw, 256
                )
                if comp_type in (2, 3):
                    self.uses_zstd = True
                meta = P3AEntryMeta(
                    name=name,
                    comp_type=comp_type,
                    comp_size=comp_size,
                    uncomp_size=uncomp_size,
                    offset=offset,
                    comp_hash=fh1,
                    uncomp_hash=fh2,
                )
                self.entries.append(meta)
                self.entry_map[name] = meta

            # Если P3ADICT идёт ПОСЛЕ таблицы записей (стандарт v1200)
            if (flags & 1) and self.zstd_dict is None:
                _try_read_p3adict()

    def read_file(self, name: str) -> bytes:
        meta = self.entry_map[name]
        with open(self.path, "rb") as f:
            f.seek(meta.offset)
            cdata = f.read(meta.comp_size)
        if meta.comp_type == 0:
            return cdata
        if meta.comp_type == 1:
            return lz4_decompress_block(cdata, meta.uncomp_size)
        if meta.comp_type == 2:
            return _zstd_decompress(cdata, None)
        if meta.comp_type == 3:
            return _zstd_decompress(cdata, self.zstd_dict)
        raise ValueError(f"Неподдерживаемый тип сжатия {meta.comp_type} в {name}")

    def save_with_modifications(
        self,
        modified_files: Dict[str, bytes],
        out_path: Optional[Path] = None,
        make_backup: bool = True,
        progress_cb=None,
    ) -> Path:
        target = Path(out_path) if out_path else self.path
        tmp_path = target.with_suffix(target.suffix + ".tmp")

        file_count = len(self.entries)
        dir_end = 48 + file_count * self.entry_size
        first_data_offset = (dir_end + 63) & ~63
        new_metas: List[P3AEntryMeta] = []

        with open(self.path, "rb") as src_f, open(tmp_path, "wb") as dst_f:
            dst_f.write(b"\x00" * first_data_offset)

            for idx, old_meta in enumerate(self.entries):
                if progress_cb and idx % 20 == 0:
                    progress_cb(idx, file_count, old_meta.name)

                cur_pos = dst_f.tell()
                pad_len = (64 - (cur_pos % 64)) % 64
                if pad_len:
                    dst_f.write(b"\x00" * pad_len)
                new_offset = dst_f.tell()

                if old_meta.name in modified_files:
                    udata = modified_files[old_meta.name]
                    cdata = lz4_compress_block(udata)
                    if len(cdata) < len(udata):
                        comp_type = 1
                        payload = cdata
                    else:
                        comp_type = 0
                        payload = udata
                    comp_hash = xxhash64(payload)
                    uncomp_hash = xxhash64(udata)
                    dst_f.write(payload)
                    new_metas.append(
                        P3AEntryMeta(
                            name=old_meta.name,
                            comp_type=comp_type,
                            comp_size=len(payload),
                            uncomp_size=len(udata),
                            offset=new_offset,
                            comp_hash=comp_hash,
                            uncomp_hash=uncomp_hash,
                        )
                    )
                else:
                    src_f.seek(old_meta.offset)
                    remaining = old_meta.comp_size
                    while remaining > 0:
                        chunk = src_f.read(min(1024 * 1024, remaining))
                        if not chunk:
                            break
                        dst_f.write(chunk)
                        remaining -= len(chunk)
                    new_metas.append(
                        P3AEntryMeta(
                            name=old_meta.name,
                            comp_type=old_meta.comp_type,
                            comp_size=old_meta.comp_size,
                            uncomp_size=old_meta.uncomp_size,
                            offset=new_offset,
                            comp_hash=old_meta.comp_hash,
                            uncomp_hash=old_meta.uncomp_hash,
                        )
                    )

            hdr_prefix = struct.pack(
                "<8sIIII", self.MAGIC, self.flags, self.version, file_count, 0
            )
            ext_hdr = struct.pack("<II", self.ext1, self.entry_size)
            h1 = xxhash64(hdr_prefix)
            h2 = xxhash64(ext_hdr)
            full_header = hdr_prefix + struct.pack("<QQ", h1, h2) + ext_hdr

            dst_f.seek(0)
            dst_f.write(full_header)
            for m in new_metas:
                name_b = m.name.encode("utf-8")
                if len(name_b) >= 256:
                    raise ValueError(f"Слишком длинное имя файла в P3A: {m.name}")
                name_padded = name_b + b"\x00" * (256 - len(name_b))
                entry_raw = name_padded + struct.pack(
                    "<6Q",
                    m.comp_type,
                    m.comp_size,
                    m.uncomp_size,
                    m.offset,
                    m.comp_hash,
                    m.uncomp_hash,
                )
                dst_f.write(entry_raw)

        if target == self.path and make_backup:
            bak_path = self.path.with_suffix(self.path.suffix + ".bak")
            if not bak_path.exists():
                shutil.copy2(self.path, bak_path)

        os.replace(tmp_path, target)
        if target == self.path:
            self._load_directory()
        if progress_cb:
            progress_cb(file_count, file_count, "Готово")
        return target


# =============================================================================
# 3. Утилиты текста, тегов, типографа и модель строки TextEntry
# =============================================================================

_CYRILLIC_RE = re.compile(r"[\u0400-\u04FF]")
_LATIN_WORD_RE = re.compile(r"\b[A-Za-z]{3,}\b")
_TAG_PATTERN = re.compile(
    r"(<[^>]{1,24}>|#[0-9A-Za-z_]{1,12}|%[0-9.]*[sdifuxX]|\\n|\\r|\n|\r|\t|\{[^{}]{1,24}\})"
)


def has_cyrillic(text: str) -> bool:
    return bool(_CYRILLIC_RE.search(text))


_CYRILLIC_KEYSYM_TO_LATIN: Dict[str, str] = {
    "cyrillic_ef": "a",
    "cyrillic_i": "b",
    "cyrillic_es": "c",
    "cyrillic_ve": "d",
    "cyrillic_u": "e",
    "cyrillic_a": "f",
    "cyrillic_pe": "g",
    "cyrillic_er": "h",
    "cyrillic_sha": "i",
    "cyrillic_o": "j",
    "cyrillic_el": "k",
    "cyrillic_de": "l",
    "cyrillic_softsign": "m",
    "cyrillic_te": "n",
    "cyrillic_shcha": "o",
    "cyrillic_ze": "p",
    "cyrillic_shorti": "q",
    "cyrillic_ka": "r",
    "cyrillic_yeru": "s",
    "cyrillic_ie": "t",
    "cyrillic_ghe": "u",
    "cyrillic_em": "v",
    "cyrillic_tse": "w",
    "cyrillic_che": "x",
    "cyrillic_en": "y",
    "cyrillic_ya": "z",
}


def resolve_latin_key(event) -> str:
    """Возвращает латинскую клавишу ('a'..'z', '0'..'9', '+', '-') независимо от раскладки клавиатуры Windows."""
    kc = getattr(event, "keycode", 0) or 0
    ks = (getattr(event, "keysym", "") or "").lower()

    # На Windows event.keycode — это аппаратный Virtual-Key (VK_*), одинаковый в любой раскладке (EN/RU/KZ/UA и др.)
    if sys.platform == "win32":
        if 65 <= kc <= 90:
            return chr(kc).lower()
        if 48 <= kc <= 57:
            return chr(kc)
        if kc in (187, 107):
            return "+"
        if kc in (189, 109):
            return "-"
        if kc == 96:
            return "0"

    if len(ks) == 1 and ks.isascii() and (ks.isalpha() or ks.isdigit()):
        return ks
    if ks in ("plus", "equal", "kp_add"):
        return "+"
    if ks in ("minus", "kp_subtract"):
        return "-"
    if ks == "kp_0":
        return "0"
    if ks in _CYRILLIC_KEYSYM_TO_LATIN:
        return _CYRILLIC_KEYSYM_TO_LATIN[ks]
    return ""


def format_review_pct(done: int, total: int, detailed: bool = False) -> str:
    """Форматирует процент вычитки: целое для текущей вкладки или точное (0.01–0.1%) для общего прогресса."""
    if total <= 0 or done <= 0:
        return "0%"
    if done >= total:
        return "100%"
    val = done * 100.0 / total
    if not detailed:
        return f"{int(val)}%"
    if val < 0.01:
        return "<0.01%"
    if val < 0.1:
        return f"{val:.2f}%"
    return f"{val:.1f}%"


def entry_progress_key(kind: str, entry: "TextEntry") -> str:
    """Устойчивый ключ строки для автосохранения вычитки/закладок (переживает пересохранение RU_MOD.p3a)."""
    if kind == "scp" and entry.func_name:
        return f"{entry.func_name}::{entry.func_seq}"
    return entry.entry_id


def _get_progress_store_path() -> Path:
    """Путь к файлу автосохранения вычитки и закладок (рядом со скриптом или в домашней папке)."""
    try:
        cand = Path(__file__).resolve().parent / "daybreak2_ru_editor_progress.json"
        if cand.parent.is_dir():
            return cand
    except Exception:
        pass
    return Path.home() / ".daybreak2_ru_editor_progress.json"


def has_untranslated_latin(text: str) -> bool:
    """Проверяет, есть ли в строке латинские слова вне игровых тегов."""
    stripped = _TAG_PATTERN.sub(" ", text)
    return bool(_LATIN_WORD_RE.search(stripped))


def extract_tags(text: str) -> List[str]:
    return _TAG_PATTERN.findall(text)


def check_tag_warning(original: str, edited: str) -> str:
    if original == edited:
        return ""
    orig_tags = [t for t in extract_tags(original) if t not in ("\n", "\r", "\t")]
    edit_tags = [t for t in extract_tags(edited) if t not in ("\n", "\r", "\t")]
    if orig_tags == edit_tags:
        return ""
    missing = []
    temp_edit = list(edit_tags)
    for t in orig_tags:
        if t in temp_edit:
            temp_edit.remove(t)
        else:
            missing.append(t)
    parts = []
    if missing:
        parts.append(f"удалены теги: {', '.join(missing[:5])}")
    if temp_edit:
        parts.append(f"добавлены теги: {', '.join(temp_edit[:5])}")
    if not parts:
        parts.append("изменён порядок тегов")
    return "⚠ " + "; ".join(parts)


def replace_symbols_in_text(
    text: str,
    pairs: Sequence[Tuple[str, str]],
    protect_tags: bool = True,
) -> Tuple[str, int]:
    """
    Заменяет указанные символы/строки по парам (src, dst).
    При protect_tags=True не затрагивает игровые теги (<C2>, #E_..., %s, \n и др.).
    Возвращает (новый_текст, количество_замен).
    """
    active = [(a, b) for a, b in pairs if a and a != b]
    if not active:
        return text, 0

    total_hits = 0
    if not protect_tags:
        s = text
        for src_s, dst_s in active:
            cnt = s.count(src_s)
            if cnt:
                s = s.replace(src_s, dst_s)
                total_hits += cnt
        return s, total_hits

    parts = _TAG_PATTERN.split(text)
    out: List[str] = []
    for idx, chunk in enumerate(parts):
        if idx % 2 == 1:
            out.append(chunk)
            continue
        s = chunk
        for src_s, dst_s in active:
            cnt = s.count(src_s)
            if cnt:
                s = s.replace(src_s, dst_s)
                total_hits += cnt
        out.append(s)
    return "".join(out), total_hits


def smart_typograph(text: str) -> str:
    """
    Умный типограф для текста игры с полной защитой игровых тегов:
    - убирает двойные пробелы и лишние пробелы перед знаками препинания;
    - заменяет ёлочки « » и фигурные кавычки “ ” „ на безопасные для шрифта игры "...";
    - заменяет " - " на " — " (при желании тире можно массово заменить через «Замена символов»).
    """
    parts = _TAG_PATTERN.split(text)
    out: List[str] = []
    for idx, chunk in enumerate(parts):
        if idx % 2 == 1:
            out.append(chunk)
            continue
        s = chunk
        s = re.sub(r" {2,}", " ", s)
        s = re.sub(r" ([.,!?;:])", r"\1", s)
        for bad_q in ("«", "»", "“", "”", "„"):
            s = s.replace(bad_q, '"')
        # В font_0.fnt игры нет длинного тире «—» и «–», поэтому используем безопасный дефис "-"
        s = s.replace("—", "-").replace("–", "-")
        out.append(s)
    return "".join(out)


def strip_tags_for_preview(text: str) -> str:
    """Убирает служебные теги для оценки реальной длины строки в игровом окне."""
    s = text.replace("\\n", "\n").replace("\\r", "")
    s = re.sub(r"<[^>]{1,24}>", "", s)
    s = re.sub(r"#[0-9A-Za-z_]{1,12}", "", s)
    return s


GAME_PREVIEW_PRESETS: Dict[str, Tuple[int, int]] = {
    "Диалог (50×3)": (50, 3),
    "Книга / Газета (52×16)": (52, 16),
    "Описание предмета (46×4)": (46, 4),
    "Широкое окно (64×8)": (64, 8),
}

# Базовый размер игрового тега <sNN> (в px) для каждого типа окна при 100% шрифте
PRESET_BASE_FONT_PX: Dict[str, int] = {
    "Диалог (50×3)": 30,
    "Книга / Газета (52×16)": 26,
    "Описание предмета (46×4)": 24,
    "Широкое окно (64×8)": 28,
}

_LEADING_FONT_TAG_RE = re.compile(r"^(?:[ \t]*<s(\d{1,3})>)+")
_ALL_LEADING_FONT_TAGS_RE = re.compile(r"<s(\d{1,3})>")


def extract_inline_font_size(text: str) -> Optional[int]:
    """Извлекает размер шрифта из начального игрового тега <sNN> (даже если перед ним пробелы или дубли)."""
    if not text:
        return None
    m = _LEADING_FONT_TAG_RE.match(text)
    if not m:
        return None
    val = int(m.group(1))
    return val if 8 <= val <= 80 else None


def split_leading_font_tag(text: str) -> Tuple[str, str]:
    """
    Отделяет начальный игровой тег <sNN> (убирая любые дубли вроде <s20><s20>) от тела текста.
    Сохраняет ведущие пробелы красной строки, если они стояли перед/после тега.
    Возвращает: ('<s20>', 'тело текста') или ('', text).
    """
    if not text:
        return "", ""
    m = _LEADING_FONT_TAG_RE.match(text)
    if not m:
        return "", text
    prefix_chunk = m.group(0)
    tags = _ALL_LEADING_FONT_TAGS_RE.findall(prefix_chunk)
    last_px = int(tags[-1])
    # Если перед тегом были пробелы красной строки — переносим их после тега
    lead_ws_m = re.match(r"^([ \t]+)", prefix_chunk)
    lead_ws = lead_ws_m.group(1) if lead_ws_m else ""
    rest = text[m.end():]
    if lead_ws and not rest.startswith((" ", "\t", "\u3000")):
        rest = lead_ws + rest
    return f"<s{last_px}>", rest


def set_inline_font_size(text: str, size_px: Optional[int]) -> str:
    """
    Устанавливает, обновляет или удаляет начальный игровой тег размера шрифта <sNN>,
    гарантированно убирая любые дубли <s20><s20>.
    """
    _, body = split_leading_font_tag(text)
    if size_px is None:
        return body
    clamped = max(10, min(60, int(size_px)))
    return f"<s{clamped}>{body}"


def visible_len(line: str) -> int:
    """Возвращает видимую длину строки в игре (без служебных тегов <C2>, #E_... и т.д.)."""
    clean = re.sub(r"<[^>]{1,24}>", "", line)
    clean = re.sub(r"#[0-9A-Za-z_]{1,12}", "", clean)
    return len(clean)


def unwrap_paragraphs(text: str) -> str:
    """
    Склеивает искусственные переносы строк внутри абзацев, сохраняя пустые строки,
    строки с красной строкой (начинающиеся с пробела/таба), заголовки в [квадратных скобках]
    и начальный тег <sNN>. Убирает лишние множественные пробелы внутри строк.
    """
    tag_prefix, body = split_leading_font_tag(text.replace("\r\n", "\n").replace("\r", "\n"))
    lines = body.split("\n")
    paragraphs: List[str] = []
    buf: List[str] = []

    def _clean_inner(s: str) -> str:
        m = re.match(r"^([ \t\u3000]*)(.*)$", s)
        lead = m.group(1) if m else ""
        core = re.sub(r" {2,}", " ", (m.group(2) if m else s).strip())
        return lead + core

    def _flush() -> None:
        if buf:
            paragraphs.append(" ".join(buf))
            buf.clear()

    for raw in lines:
        if not raw.strip():
            _flush()
            paragraphs.append("")
            continue
        starts_new = (
            raw.startswith(" ")
            or raw.startswith("\u3000")
            or raw.startswith("\t")
            or raw.lstrip().startswith("[")
        )
        if starts_new and buf:
            _flush()
            buf.append(_clean_inner(raw))
        elif not buf:
            buf.append(_clean_inner(raw))
        else:
            if buf[-1].lstrip().startswith("[") and buf[-1].rstrip().endswith("."):
                _flush()
                buf.append(_clean_inner(raw))
            else:
                buf.append(re.sub(r" {2,}", " ", raw.strip()))
    _flush()
    return tag_prefix + "\n".join(paragraphs)


def wrap_text_to_width(text: str, width: int = 52) -> str:
    """
    Аккуратный перенос слов по ширине игрового окна (в видимых символах).
    Сохраняет начальный тег <sNN>, красную строку (ведущие пробелы абзаца) и игровые теги.
    """
    width = max(16, int(width))
    tag_prefix, body = split_leading_font_tag(text.replace("\r\n", "\n").replace("\r", "\n"))
    out_lines: List[str] = []
    for para in body.split("\n"):
        if not para.strip():
            out_lines.append("")
            continue
        m = re.match(r"^([ \t\u3000]*)(.*)$", para)
        lead = m.group(1) if m else ""
        # Ограничиваем красную строку, чтобы не съедала полстроки
        if len(lead) > 6:
            lead = "  "
        core = m.group(2).strip() if m else para.strip()
        words = core.split()
        if not words:
            out_lines.append(lead)
            continue

        cur = lead + words[0]
        for w in words[1:]:
            cand = cur + " " + w
            if visible_len(cand) <= width:
                cur = cand
            else:
                out_lines.append(cur)
                cur = w
        out_lines.append(cur)
    return tag_prefix + "\n".join(out_lines)


def _wrap_single_paragraph(para: str, width: int) -> List[str]:
    """Переносит один абзац по ширине width (в видимых символах), сохраняя красную строку."""
    if not para.strip():
        return [""]
    m = re.match(r"^([ \t\u3000]*)(.*)$", para)
    lead = m.group(1) if m else ""
    if len(lead) > 6:
        lead = "  "
    core = m.group(2).strip() if m else para.strip()
    words = core.split()
    if not words:
        return [lead]
    out: List[str] = []
    cur = lead + words[0]
    for w in words[1:]:
        cand = cur + " " + w
        if visible_len(cand) <= width:
            cur = cand
        else:
            out.append(cur)
            cur = w
    out.append(cur)
    return out


def _fit_paragraphs_to_box(paras: List[str], width: int, max_lines: Optional[int]) -> List[List[str]]:
    """
    Перевёрстывает список абзацев под ширину width и (если задано) под ручной лимит max_lines
    без потери слов. Ступени уплотнения:
      1) Обычный перенос под width;
      2) Удаление пустых строк между абзацами (по одной, начиная с конца);
      3) Уменьшение красных строк (2+ пробела -> 1 -> 0);
      4) Слияние смежных абзацев с максимальным выигрышем по строкам (не трогая [Заголовок] до последнего).
    Возвращает список обёрнутых абзацев (каждый — список строк), чтобы точно сохранять границы абзацев.
    """
    cur_paras = list(paras)

    def _wrap_all(ps: List[str]) -> List[List[str]]:
        return [_wrap_single_paragraph(p, width) for p in ps]

    def _count(wrapped_ps: List[List[str]]) -> int:
        return sum(len(wp) for wp in wrapped_ps)

    wrapped = _wrap_all(cur_paras)
    if max_lines is None or max_lines < 1 or _count(wrapped) <= max_lines:
        return wrapped

    # Ступень 2: постепенно убираем пустые строки между абзацами
    for idx in range(len(cur_paras) - 1, -1, -1):
        if not cur_paras[idx].strip():
            cur_paras.pop(idx)
            wrapped = _wrap_all(cur_paras)
            if _count(wrapped) <= max_lines:
                return wrapped

    # Ступень 3: уменьшаем красную строку (сначала до 1 пробела, потом до 0)
    for target_lead in (1, 0):
        changed = False
        for i, p in enumerate(cur_paras):
            m = re.match(r"^([ \t\u3000]+)(.*)$", p)
            if m and len(m.group(1)) > target_lead:
                cur_paras[i] = (" " * target_lead) + m.group(2)
                changed = True
        if changed:
            wrapped = _wrap_all(cur_paras)
            if _count(wrapped) <= max_lines:
                return wrapped

    # Ступень 4: сливаем смежные абзацы (сначала основные, заголовок в [скобках] — в последнюю очередь)
    while _count(wrapped) > max_lines and len(cur_paras) > 1:
        best_idx = -1
        best_gain = -1
        best_spare = -1
        for i in range(len(cur_paras) - 1):
            is_header = (i == 0 and cur_paras[0].lstrip().startswith("["))
            if is_header and len(cur_paras) > 2:
                continue
            merged_p = cur_paras[i].rstrip() + " " + cur_paras[i + 1].lstrip()
            before_n = len(wrapped[i]) + len(wrapped[i + 1])
            after_n = len(_wrap_single_paragraph(merged_p, width))
            gain = before_n - after_n
            spare = width - visible_len(wrapped[i][-1]) if wrapped[i] else 0
            if (gain, spare) > (best_gain, best_spare):
                best_gain = gain
                best_spare = spare
                best_idx = i
        if best_idx < 0:
            break
        cur_paras[best_idx] = cur_paras[best_idx].rstrip() + " " + cur_paras[best_idx + 1].lstrip()
        cur_paras.pop(best_idx + 1)
        wrapped = _wrap_all(cur_paras)

    return wrapped


def fit_text_to_box(text: str, width: int = 52, max_lines: Optional[int] = None) -> str:
    """Перевёрстывает текст под заданные ширину и лимит строк с сохранением начального <sNN>."""
    if not text:
        return text
    width = max(16, int(width))
    tag_prefix, body = split_leading_font_tag(text.replace("\r\n", "\n").replace("\r", "\n"))
    _, unwrapped = split_leading_font_tag(unwrap_paragraphs(body))
    wrapped_paras = _fit_paragraphs_to_box(unwrapped.split("\n"), width, max_lines)
    flat = [ln for wp in wrapped_paras for ln in wp]
    return tag_prefix + "\n".join(flat)


def align_text(text: str, mode: str, width: int = 52, max_lines: Optional[int] = None) -> str:
    """
    Выравнивание текста как в Word с защитой начального тега <sNN>:
      - 'left': по левому краю (убирает лишние пробелы)
      - 'center': по центру заданной ширины
      - 'right': по правому краю заданной ширины
      - 'justify': ВСЕГДА перевёрстывает абзацы под актуальную ширину (width) и ручной лимит строк
        (max_lines, если задан), а затем аккуратно дотягивает пробелы без огромных дыр,
        не растягивая последнюю строку каждого абзаца.
    """
    if not text:
        return text
    width = max(16, int(width))
    tag_prefix, body = split_leading_font_tag(text.replace("\r\n", "\n").replace("\r", "\n"))

    if mode == "justify":
        _, unwrapped = split_leading_font_tag(unwrap_paragraphs(body))
        wrapped_paras = _fit_paragraphs_to_box(unwrapped.split("\n"), width, max_lines)
        out: List[str] = []
        for wp in wrapped_paras:
            for i, ln in enumerate(wp):
                if not ln.strip():
                    out.append("")
                    continue
                is_last_in_para = (i == len(wp) - 1)
                m = re.match(r"^([ \t\u3000]*)(.*)$", ln)
                lead = m.group(1) if m else ""
                words = (m.group(2) if m else ln).split()
                if is_last_in_para or len(words) < 2:
                    out.append(lead + " ".join(words))
                    continue
                base_vis = visible_len(lead) + sum(visible_len(w) for w in words) + (len(words) - 1)
                extra = width - base_vis
                gaps = len(words) - 1
                if extra <= 0 or base_vis < int(width * 0.65) or extra > gaps * 2:
                    out.append(lead + " ".join(words))
                    continue
                base_add, rem = divmod(extra, gaps)
                built = [lead + words[0]]
                for gi, w in enumerate(words[1:]):
                    spaces = 1 + base_add + (1 if gi < rem else 0)
                    built.append((" " * spaces) + w)
                out.append("".join(built))
        res_body = "\n".join(out)
        if body.strip() and not res_body.strip():
            return tag_prefix + body
        return tag_prefix + res_body

    lines = body.split("\n")
    out_other: List[str] = []

    for ln in lines:
        if not ln.strip():
            out_other.append("")
            continue
        if mode == "left":
            m = re.match(r"^([ \u3000]{0,4})(.*)$", ln)
            lead = m.group(1) if m else ""
            core = re.sub(r" {2,}", " ", (m.group(2) if m else ln).strip())
            out_other.append(lead + core)
        elif mode == "center":
            core = re.sub(r" {2,}", " ", ln.strip())
            pad = max(0, (width - visible_len(core)) // 2)
            out_other.append((" " * pad) + core)
        elif mode == "right":
            core = re.sub(r" {2,}", " ", ln.strip())
            pad = max(0, width - visible_len(core))
            out_other.append((" " * pad) + core)
        else:
            out_other.append(ln)
    res_body = "\n".join(out_other)
    if body.strip() and not res_body.strip():
        return tag_prefix + body
    return tag_prefix + res_body


def indent_text(text: str, delta: int = 2, first_line_only: bool = False) -> str:
    """
    Добавляет или уменьшает отступ строк (delta > 0 — увеличить, delta < 0 — уменьшить),
    всегда сохраняя начальный тег <sNN> в самом начале строки (перед пробелами).
    """
    tag_prefix, body = split_leading_font_tag(text)
    lines = body.split("\n")
    out: List[str] = []
    prev_blank = True
    for ln in lines:
        if not ln.strip():
            out.append("")
            prev_blank = True
            continue
        is_para_start = prev_blank or ln.startswith(" ") or ln.startswith("\u3000")
        apply_here = (not first_line_only) or is_para_start
        if apply_here:
            if delta > 0:
                out.append((" " * delta) + ln)
            else:
                rem = abs(delta)
                s = ln
                while rem > 0 and s and s[0] in (" ", "\t", "\u3000"):
                    s = s[1:]
                    rem -= 1
                out.append(s)
        else:
            out.append(ln)
        prev_blank = False
    return tag_prefix + "\n".join(out)


def analyze_game_overflow(text: str, max_width: int, max_lines: int) -> Tuple[List[str], List[int], bool, int]:
    """
    Анализирует отображение текста в игровом окне размером (max_width × max_lines).
    Возвращает: (видимые_строки, номера_строк_выходящих_за_правый_край_1based, выход_за_высоту, макс_ширина).
    """
    clean = strip_tags_for_preview(text)
    lines = clean.split("\n")
    over_x = [i + 1 for i, ln in enumerate(lines) if len(ln) > max_width]
    over_y = len(lines) > max_lines
    max_w = max((len(ln) for ln in lines), default=0)
    return lines, over_x, over_y, max_w


class GameFontManager:
    """
    Читает и безопасно патчит бинарные шрифты Falcom FCV/FLTI (asset/common/font/font_*.fnt)
    внутри RU_MOD.p3a:
      - изменяет глобальный масштаб шрифта в игре (через header.font_size @ offset 12);
      - позволяет подстроить межбуквенный интервал (tracking_px на x_advance каждого глифа);
      - пересчитывает реальную вместимость окон игры (символов/строк) под актуальный масштаб;
      - проверяет наличие каждого символа в таблице 7557 глифов font_0.fnt.
    """
    BASE_HEADER_SIZE = 68  # Стандартный font_size в оригинальном font_0.fnt Daybreak 2
    AVG_RU_ADVANCE = 29.25

    def __init__(self) -> None:
        self.loaded: bool = False
        self.fnt_vpaths: List[str] = []
        self.raw_fnt_map: Dict[str, bytes] = {}
        self.orig_header_size: int = self.BASE_HEADER_SIZE
        self.scale_pct: int = 100
        self.tracking_px: int = 0
        self.glyph_advances: Dict[int, int] = {}
        self.modified: bool = False

    def reset(self) -> None:
        self.loaded = False
        self.fnt_vpaths.clear()
        self.raw_fnt_map.clear()
        self.orig_header_size = self.BASE_HEADER_SIZE
        self.scale_pct = 100
        self.tracking_px = 0
        self.glyph_advances.clear()
        self.modified = False

    def load_from_p3a(self, p3a: "P3AArchive") -> bool:
        self.reset()
        fnt_entries = [m.name for m in p3a.entries if m.name.lower().endswith(".fnt")]
        if not fnt_entries:
            return False
        self.fnt_vpaths = sorted(fnt_entries)
        for vp in self.fnt_vpaths:
            try:
                self.raw_fnt_map[vp] = p3a.read_file(vp)
            except Exception:
                pass
        primary = next((self.raw_fnt_map[vp] for vp in self.fnt_vpaths if vp in self.raw_fnt_map), None)
        if not primary or len(primary) < 40 or primary[:4] != b"FCV\x00" or primary[32:36] != b"FLTI":
            return False

        glyph_count = struct.unpack_from("<I", primary, 8)[0]
        hdr_size = struct.unpack_from("<H", primary, 12)[0]
        flti_size = struct.unpack_from("<I", primary, 36)[0]
        if hdr_size < 20 or hdr_size > 200 or flti_size < glyph_count * 24:
            return False

        self.orig_header_size = hdr_size
        self.scale_pct = max(70, min(120, int(round(self.BASE_HEADER_SIZE * 100.0 / hdr_size))))

        adv_map: Dict[int, int] = {}
        for i in range(glyph_count):
            off = 40 + i * 24
            if off + 24 > len(primary):
                break
            cp = struct.unpack_from("<I", primary, off)[0]
            adv = struct.unpack_from("<H", primary, off + 22)[0]
            adv_map[cp] = adv
        self.glyph_advances = adv_map
        self.loaded = True
        return True

    def target_header_size(self) -> int:
        return max(40, min(120, int(round(self.BASE_HEADER_SIZE * 100.0 / max(50, self.scale_pct)))))

    def horiz_scale_factor(self) -> float:
        size_ratio = self.BASE_HEADER_SIZE / float(self.target_header_size())
        track_ratio = max(0.75, (self.AVG_RU_ADVANCE + self.tracking_px) / self.AVG_RU_ADVANCE)
        return size_ratio * track_ratio

    def vert_scale_factor(self) -> float:
        return self.BASE_HEADER_SIZE / float(self.target_header_size())

    def effective_preset(self, preset_name: str, inline_size_px: Optional[int] = None) -> Tuple[int, int]:
        base_w, base_ml = GAME_PREVIEW_PRESETS.get(preset_name, (50, 3))
        inline_ratio = 1.0
        if inline_size_px is not None:
            base_px = PRESET_BASE_FONT_PX.get(preset_name, 26)
            inline_ratio = max(0.45, min(1.8, float(inline_size_px) / float(base_px)))
        eff_w = max(20, min(150, int(round(base_w / (self.horiz_scale_factor() * inline_ratio)))))
        eff_ml = max(1, min(70, int(round(base_ml / (self.vert_scale_factor() * inline_ratio)))))
        return eff_w, eff_ml

    def missing_chars(self, text: str) -> List[str]:
        if not self.loaded or not self.glyph_advances:
            return []
        clean = strip_tags_for_preview(text)
        seen: Dict[str, None] = {}
        for ch in clean:
            cp = ord(ch)
            if cp <= 32 or ch in ("\r", "\n", "\t"):
                continue
            if cp not in self.glyph_advances:
                seen[ch] = None
        return list(seen.keys())

    def build_patched_fnt(self, raw_fnt: bytes) -> bytes:
        if len(raw_fnt) < 40 or raw_fnt[:4] != b"FCV\x00" or raw_fnt[32:36] != b"FLTI":
            return raw_fnt
        buf = bytearray(raw_fnt)
        new_hdr_size = self.target_header_size()
        struct.pack_into("<H", buf, 12, new_hdr_size)

        if self.tracking_px != 0:
            glyph_count = struct.unpack_from("<I", buf, 8)[0]
            for i in range(glyph_count):
                off = 40 + i * 24
                if off + 24 > len(buf):
                    break
                gw = struct.unpack_from("<H", buf, off + 12)[0]
                old_adv = struct.unpack_from("<H", buf, off + 22)[0]
                min_adv = max(4, gw - 2)
                new_adv = max(min_adv, min(120, old_adv + self.tracking_px))
                struct.pack_into("<H", buf, off + 22, new_adv)
        return bytes(buf)

    def build_all_patches(self) -> Dict[str, bytes]:
        if not self.loaded or not self.modified:
            return {}
        return {vp: self.build_patched_fnt(raw) for vp, raw in self.raw_fnt_map.items()}


@dataclass
class TextEntry:
    entry_id: str
    context: str
    original: str
    edited: str
    locations: List[int]
    extra: str = ""
    func_name: str = ""         # Имя функции в #scp (например EV_00_01_00 или TK_PAULETTE)
    func_seq: int = 0           # Порядковый номер строки внутри функции (для сопоставления с EN)
    first_ptr: int = 0          # Минимальный адрес указателя в байткоде (хронологический порядок)
    english: str = ""           # Оригинальный английский текст (если подключён)
    reviewed: bool = False      # Отметка «✓ Проверено»
    bookmarked: bool = False    # Отметка «★ Закладка»
    ai_edited: bool = False     # Отметка «🤖 ИИ» (отредактировано ИИ, горит синим)
    scp_slots: List[int] = field(default_factory=list)  # Слоты ptr_pos многострочной реплики #scp (сверху вниз)
    mirror_slots: List[List[int]] = field(default_factory=list)  # Связанные зеркальные слоты (таблица до кода -> правятся синхронно)

    @property
    def is_modified(self) -> bool:
        return self.edited != self.original

    @property
    def warning(self) -> str:
        return check_tag_warning(self.original, self.edited)


def _is_clean_utf8_string(data: bytes, off: int) -> Optional[str]:
    if off <= 0 or off >= len(data):
        return None
    end = data.find(b"\x00", off)
    if end == -1:
        return None
    try:
        s = data[off:end].decode("utf-8")
    except UnicodeDecodeError:
        return None
    for ch in s:
        o = ord(ch)
        if o < 0x20 and ch not in ("\n", "\r", "\t"):
            return None
    return s


# =============================================================================
# 4. Парсеры и патчеры: #scp (.dat), #TBL (.tbl), YAML (.yaml)
# =============================================================================

_SCP_PTR_RE = re.compile(rb"(?=(\x00[\x00\x04][\x00-\xff]{3}[\xc0-\xff]))")


def parse_scp_functions(data: bytes) -> List[Tuple[int, str]]:
    """Возвращает отсортированный список (code_off, func_name) всех функций скрипта #scp."""
    if len(data) < 24 or data[:4] != b"#scp":
        return []
    _, func_off, func_cnt, _, _, _ = struct.unpack_from("<4sIIIII", data, 0)
    funcs: List[Tuple[int, str]] = []
    n = len(data)
    for i in range(func_cnt):
        base = func_off + i * 32
        if base + 32 > n:
            break
        code_off = struct.unpack_from("<I", data, base)[0]
        name_tagged = struct.unpack_from("<I", data, base + 28)[0]
        fname = ""
        if (name_tagged >> 30) == 3:
            noff = name_tagged & 0x3FFFFFFF
            if 0 < noff < n:
                end = data.find(b"\x00", noff)
                if end != -1:
                    fname = data[noff:end].decode("utf-8", errors="replace")
        funcs.append((code_off, fname))
    funcs.sort(key=lambda x: x[0])
    return funcs


_SCP_NEWLINE_GAP = b"\x00\x04\x0a\x00\x00\x40\x00\x04"
_SCP_PRECODE_GAP = b"\x00\x00\x00\x00\x0a\x00\x00\x40\x00\x00\x00\x00"


def _is_scp_code_nl_gap(data: bytes, p1: int, p2: int) -> bool:
    """Проверяет, разделены ли два указателя в байткоде #scp переносом строки 0x0A (12Б или 15Б с 0x26 <line>)."""
    d = p2 - p1
    if d == 12:
        return data[p1 + 4 : p2] == _SCP_NEWLINE_GAP
    if d == 15:
        # В NPC-скриптах (c2000.dat и др.) между PUSH_INT(0x0A) и PUSH_STR стоит 3-байтовый опкод строки 26 xx yy
        return (
            data[p1 + 4 : p1 + 10] == b"\x00\x04\x0a\x00\x00\x40"
            and data[p1 + 10] == 0x26
            and data[p1 + 13 : p1 + 15] == b"\x00\x04"
        )
    return False


def parse_scp_file(data: bytes) -> List[TextEntry]:
    """
    Извлекает все строковые литералы, их функции и точные адреса указателей из #scp.
    - Склеивает многострочные реплики сюжета (12Б) и NPC (15Б с опкодом 0x26), разворачивая
      их из стекового порядка (снизу вверх) в естественный порядок чтения (сверху вниз).
    - Автоматически связывает зеркальные дубликаты из таблицы до кода (0x047B28 и т.п.)
      с соответствующими репликами функций (TK_* / EV_*), чтобы их не приходилось править дважды!
    """
    if len(data) < 24 or data[:4] != b"#scp":
        return []
    _, func_off, func_cnt, _, _, _ = struct.unpack_from("<4sIIIII", data, 0)

    func_name_offs: Set[int] = set()
    func_ptr_positions: Set[int] = set()
    funcs_sorted: List[Tuple[int, str]] = []
    n = len(data)

    for i in range(func_cnt):
        base = func_off + i * 32
        if base + 32 > n:
            break
        code_off = struct.unpack_from("<I", data, base)[0]
        name_tagged = struct.unpack_from("<I", data, base + 28)[0]
        fname = ""
        if (name_tagged >> 30) == 3:
            noff = name_tagged & 0x3FFFFFFF
            func_name_offs.add(noff)
            func_ptr_positions.add(base + 28)
            if 0 < noff < n:
                end = data.find(b"\x00", noff)
                if end != -1:
                    fname = data[noff:end].decode("utf-8", errors="replace")
        funcs_sorted.append((code_off, fname))

    funcs_sorted.sort(key=lambda x: x[0])
    func_starts = [f[0] for f in funcs_sorted]
    first_code = func_starts[0] if func_starts else 0

    def _find_func(ptr_pos: int) -> str:
        idx = bisect.bisect_right(func_starts, ptr_pos) - 1
        if 0 <= idx < len(funcs_sorted):
            return funcs_sorted[idx][1]
        return ""

    decoded_cache: Dict[int, Optional[str]] = {}
    occurrences: List[Tuple[int, int, str, str]] = []  # (ptr_pos, str_off, text, fname)

    for m in _SCP_PTR_RE.finditer(data):
        ptr_pos = m.start() + 2
        if ptr_pos in func_ptr_positions:
            continue
        val = struct.unpack_from("<I", data, ptr_pos)[0]
        str_off = val & 0x3FFFFFFF
        if str_off <= ptr_pos or str_off >= n:
            continue
        if str_off in func_name_offs:
            continue
        if str_off in decoded_cache:
            s = decoded_cache[str_off]
        else:
            s = _is_clean_utf8_string(data, str_off)
            decoded_cache[str_off] = s
        if s is None:
            continue
        fname = _find_func(ptr_pos)
        occurrences.append((ptr_pos, str_off, s, fname))

    # Разделяем на: (1) записи в функциях (code) и (2) записи до кода (precode — таблица зеркал NPC)
    code_items: List[Tuple[int, str, str, List[int], List[int], str]] = []
    pre_items: List[Tuple[int, str, str, List[int], List[int], str]] = []
    code_standalone: Dict[int, Tuple[List[int], str, str]] = {}
    pre_standalone: Dict[int, Tuple[List[int], str, str]] = {}

    i = 0
    occ_n = len(occurrences)
    while i < occ_n:
        p_i, off_i, s_i, fn_i = occurrences[i]
        in_pre = (p_i < first_code)
        j = i
        if in_pre:
            # В таблице до кода строки уже идут сверху вниз с шагом 16 байт
            while (
                j + 1 < occ_n
                and occurrences[j + 1][0] < first_code
                and occurrences[j + 1][0] - occurrences[j][0] == 16
                and data[occurrences[j][0] + 4 : occurrences[j + 1][0]] == _SCP_PRECODE_GAP
            ):
                j += 1
        else:
            # В байткоде функций строки идут на стеке снизу вверх с шагом 12Б или 15Б (с опкодом 0x26)
            while (
                j + 1 < occ_n
                and occurrences[j + 1][3] == fn_i
                and _is_scp_code_nl_gap(data, occurrences[j][0], occurrences[j + 1][0])
            ):
                j += 1

        if j > i:
            chain = occurrences[i : j + 1]
            top_down = chain if in_pre else list(reversed(chain))
            if any(item[2] for item in top_down):
                slots = [item[0] for item in top_down]
                line_texts = [item[2] for item in top_down]
                while len(line_texts) > 1 and line_texts[-1] == "":
                    line_texts.pop()
                full_text = "\n".join(line_texts)
                first_ptr = chain[0][0]
                rec = (first_ptr, fn_i, full_text, slots, slots, f"scp_m_{slots[0]:08x}")
                if in_pre:
                    pre_items.append(rec)
                else:
                    code_items.append(rec)
            i = j + 1
        else:
            if s_i != "":
                target_map = pre_standalone if in_pre else code_standalone
                rec_s = target_map.get(off_i)
                if rec_s is None:
                    target_map[off_i] = ([p_i], fn_i, s_i)
                else:
                    rec_s[0].append(p_i)
            i += 1

    # Собираем все записи внутри функций (code)
    code_combined: List[Tuple[int, str, str, List[int], List[int], str]] = list(code_items)
    for str_off, (ptrs, fname, s) in code_standalone.items():
        code_combined.append((ptrs[0], fname, s, ptrs, [], f"scp_{str_off:08x}"))
    code_combined.sort(key=lambda item: item[0])

    # Собираем все записи до кода (precode)
    pre_combined: List[Tuple[int, str, str, List[int], List[int], str]] = list(pre_items)
    for str_off, (ptrs, fname, s) in pre_standalone.items():
        pre_combined.append((ptrs[0], fname, s, ptrs, [], f"scp_{str_off:08x}"))
    pre_combined.sort(key=lambda item: item[0])

    # Индексируем записи функций по тексту, чтобы автоматически привязать зеркальные дубли из precode
    code_by_text: Dict[str, List[int]] = {}
    for idx_c, item in enumerate(code_combined):
        code_by_text.setdefault(item[2], []).append(idx_c)

    mirrors_for_code: Dict[int, List[List[int]]] = {}
    unmatched_pre: List[Tuple[int, str, str, List[int], List[int], str]] = []
    for p_item in pre_combined:
        _, _, p_text, p_locs, p_slots, _ = p_item
        c_indices = code_by_text.get(p_text)
        if c_indices:
            # Привязываем слоты зеркала ко всем совпавшим записям в функциях (обычно 1 запись в TK_*)
            mirror_group = list(p_slots) if p_slots else list(p_locs)
            # Если совпадений несколько, привязываем к первому с тем же числом слотов (или к первому)
            chosen_idx = c_indices[0]
            if p_slots:
                for ci in c_indices:
                    if len(code_combined[ci][4]) == len(p_slots):
                        chosen_idx = ci
                        break
            mirrors_for_code.setdefault(chosen_idx, []).append(mirror_group)
        else:
            unmatched_pre.append(p_item)

    # Строим финальный список TextEntry в хронологическом порядке
    final_records: List[Tuple[int, str, str, List[int], List[int], str, List[List[int]]]] = []
    for idx_c, item in enumerate(code_combined):
        final_records.append((*item, mirrors_for_code.get(idx_c, [])))
    for item in unmatched_pre:
        final_records.append((*item, []))
    final_records.sort(key=lambda r: r[0])

    func_counters: Dict[str, int] = {}
    entries: List[TextEntry] = []
    for first_ptr, fname, s, ptrs, slots, eid, m_slots in final_records:
        seq = func_counters.get(fname, 0)
        func_counters[fname] = seq + 1
        base_ctx = f"{fname} #{seq + 1}" if fname else f"0x{first_ptr:06X}"
        badges = []
        if slots:
            badges.append(f"💬{len(slots)} стр.")
        elif len(ptrs) > 1:
            badges.append(f"×{len(ptrs)}")
        if m_slots:
            badges.append("🔗")
        ctx = f"{base_ctx} [{' '.join(badges)}]" if badges else base_ctx
        entries.append(
            TextEntry(
                entry_id=eid,
                context=ctx,
                original=s,
                edited=s,
                locations=ptrs,
                func_name=fname,
                func_seq=seq,
                first_ptr=first_ptr,
                scp_slots=slots,
                mirror_slots=m_slots,
            )
        )
    return entries


def _fast_scp_cyrillic_funcs(data: bytes) -> Tuple[List[Tuple[int, str]], Set[str]]:
    """
    Сверхбыстрое сканирование #scp для построения индекса хронологии (в ~25-30 раз быстрее полного parse_scp_file):
    возвращает (funcs_sorted, множество функций, в которых есть кириллические строки).
    """
    funcs = parse_scp_functions(data)
    if not funcs:
        return [], set()
    n = len(data)
    func_starts = [f[0] for f in funcs]
    cyr_funcs: Set[str] = set()
    interesting_ranges: List[Tuple[int, int, str]] = []
    for i, (start, fname) in enumerate(funcs):
        if not fname:
            continue
        is_npc = fname.startswith("TK_") and not fname.lower().startswith("tk_npc_setting")
        is_story = _classify_story_chapter(fname) is not None
        if not (is_npc or is_story):
            continue
        end = func_starts[i + 1] if i + 1 < len(funcs) else n
        interesting_ranges.append((start, end, fname))

    for start, end, fname in interesting_ranges:
        pos = start
        while pos < end - 6:
            p = data.find(b"\x00\x04", pos, end - 4)
            if p == -1:
                break
            b_hi = data[p + 5]
            if b_hi >= 0xC0:
                val = struct.unpack_from("<I", data, p + 2)[0]
                str_off = val & 0x3FFFFFFF
                if p + 2 < str_off < n:
                    s_end = data.find(b"\x00", str_off, min(n, str_off + 256))
                    if s_end != -1 and s_end > str_off:
                        chunk = data[str_off:s_end]
                        if b"\xd0" in chunk or b"\xd1" in chunk:
                            cyr_funcs.add(fname)
                            break
            pos = p + 2
    return funcs, cyr_funcs


def patch_scp_file(data: bytes, entries: Sequence[TextEntry]) -> bytes:
    modified = [e for e in entries if e.is_modified]
    if not modified:
        return data

    buf = bytearray(data)
    if buf and buf[-1] != 0:
        buf.append(0)

    dedup: Dict[bytes, int] = {}

    def _alloc_str(text_val: str) -> int:
        encoded = text_val.encode("utf-8") + b"\x00"
        if encoded in dedup:
            return dedup[encoded]
        new_off = len(buf)
        if new_off >= 0x3FFFFFFF:
            raise OverflowError("Превышен максимальный размер файла #scp (1 ГБ).")
        buf.extend(encoded)
        dedup[encoded] = new_off
        return new_off

    def _patch_slot_group(slots: Sequence[int], edited_text: str) -> None:
        k = len(slots)
        if k == 0:
            return
        if k == 1:
            tagged_ptr = 0xC0000000 | _alloc_str(edited_text)
            struct.pack_into("<I", buf, slots[0], tagged_ptr)
            return
        lines = edited_text.replace("\r\n", "\n").replace("\r", "\n").split("\n")
        if len(lines) == k:
            slot_texts = lines
        elif len(lines) < k:
            slot_texts = lines + [""] * (k - len(lines))
        else:
            slot_texts = lines[: k - 1] + ["\n".join(lines[k - 1 :])]
        for ptr_pos, stxt in zip(slots, slot_texts):
            tagged_ptr = 0xC0000000 | _alloc_str(stxt)
            struct.pack_into("<I", buf, ptr_pos, tagged_ptr)

    for e in modified:
        if e.scp_slots:
            _patch_slot_group(e.scp_slots, e.edited)
        else:
            tagged_ptr = 0xC0000000 | _alloc_str(e.edited)
            for ptr_pos in e.locations:
                struct.pack_into("<I", buf, ptr_pos, tagged_ptr)
        # Синхронно обновляем все привязанные зеркальные копии (например, таблицу до кода в NPC-файлах)
        for m_group in e.mirror_slots:
            if e.scp_slots or len(m_group) > 1:
                _patch_slot_group(m_group, e.edited)
            else:
                tagged_ptr = 0xC0000000 | _alloc_str(e.edited)
                for ptr_pos in m_group:
                    struct.pack_into("<I", buf, ptr_pos, tagged_ptr)

    return bytes(buf)


def parse_tbl_file(data: bytes) -> List[TextEntry]:
    if len(data) < 8 or data[:4] != b"#TBL":
        return []
    _, hcount = struct.unpack_from("<4sI", data, 0)
    headers = []
    pos = 8
    heap_start = 8 + hcount * 80
    for _ in range(hcount):
        hname = data[pos : pos + 64].split(b"\x00", 1)[0].decode("utf-8", errors="replace")
        _, data_off, row_len, row_cnt = struct.unpack_from("<IIII", data, pos + 64)
        headers.append((hname, data_off, row_len, row_cnt))
        heap_start = max(heap_start, data_off + row_len * row_cnt)
        pos += 80

    entries: List[TextEntry] = []
    for h_idx, (hname, data_off, row_len, row_cnt) in enumerate(headers):
        if row_cnt == 0 or row_len < 8:
            continue
        str_cols: List[int] = []
        for col in range(0, row_len - 7, 8):
            all_valid = True
            non_empty = 0
            for r in range(row_cnt):
                val = struct.unpack_from("<Q", data, data_off + r * row_len + col)[0]
                if val == 0:
                    continue
                if val < heap_start or val >= len(data):
                    all_valid = False
                    break
                s = _is_clean_utf8_string(data, val)
                if s is None:
                    all_valid = False
                    break
                if s:
                    non_empty += 1
            if all_valid and non_empty > 0:
                str_cols.append(col)

        for r in range(row_cnt):
            for col in str_cols:
                ptr_pos = data_off + r * row_len + col
                str_off = struct.unpack_from("<Q", data, ptr_pos)[0]
                if str_off == 0:
                    continue
                s = _is_clean_utf8_string(data, str_off)
                if s is None or s == "":
                    continue
                entries.append(
                    TextEntry(
                        entry_id=f"tbl_{h_idx}_{r}_{col}",
                        context=f"{hname}[{r}]+{col}",
                        original=s,
                        edited=s,
                        locations=[ptr_pos],
                    )
                )
    return entries


def patch_tbl_file(data: bytes, entries: Sequence[TextEntry]) -> bytes:
    modified = [e for e in entries if e.is_modified]
    if not modified:
        return data

    buf = bytearray(data)
    if buf and buf[-1] != 0:
        buf.append(0)

    dedup: Dict[bytes, int] = {}
    for e in modified:
        encoded = e.edited.encode("utf-8") + b"\x00"
        if encoded in dedup:
            new_off = dedup[encoded]
        else:
            new_off = len(buf)
            buf.extend(encoded)
            dedup[encoded] = new_off
        for ptr_pos in e.locations:
            struct.pack_into("<Q", buf, ptr_pos, new_off)

    return bytes(buf)


_YAML_KV_RE = re.compile(r'^([A-Za-z0-9_.-]+)(\s*:\s*)"((?:[^"\\]|\\.)*)"(\s*(?:#.*)?)$')


def _unescape_yaml_double_quoted(raw: str) -> str:
    return (
        raw.replace('\\"', '"')
        .replace("\\n", "\n")
        .replace("\\r", "\r")
        .replace("\\t", "\t")
        .replace("\\\\", "\\")
    )


def _escape_yaml_double_quoted(text: str) -> str:
    return (
        text.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\r", "\\r")
        .replace("\n", "\\n")
        .replace("\t", "\\t")
    )


def parse_yaml_file(text: str) -> List[TextEntry]:
    entries: List[TextEntry] = []
    for line_no, line in enumerate(text.splitlines()):
        m = _YAML_KV_RE.match(line)
        if not m:
            continue
        key, sep, raw_val, suffix = m.groups()
        val = _unescape_yaml_double_quoted(raw_val)
        entries.append(
            TextEntry(
                entry_id=f"yaml_{line_no}_{key}",
                context=key,
                original=val,
                edited=val,
                locations=[line_no],
                extra=json.dumps({"key": key, "sep": sep, "suffix": suffix}, ensure_ascii=False),
            )
        )
    return entries


def patch_yaml_file(text: str, entries: Sequence[TextEntry]) -> str:
    modified = {e.locations[0]: e for e in entries if e.is_modified}
    if not modified:
        return text

    had_trailing_nl = text.endswith("\n")
    line_ending = "\r\n" if "\r\n" in text else "\n"
    lines = text.splitlines()
    for line_no, e in modified.items():
        meta = json.loads(e.extra)
        escaped = _escape_yaml_double_quoted(e.edited)
        lines[line_no] = f'{meta["key"]}{meta["sep"]}"{escaped}"{meta["suffix"]}'

    result = line_ending.join(lines)
    if had_trailing_nl:
        result += line_ending
    return result


# =============================================================================
# 5. Хранилище английского оригинала (EnglishReferenceStore)
# =============================================================================

_SCP_TECH_RE = re.compile(
    r"^(?:"
    r"<?#E[^\s>]*>?"
    r"|Ani[A-Z][A-Za-z0-9_]*"
    r"|(?:chr|evc|svis|npc|map|eff|bgm|se|vo|snd|cam|pt|obj|itm|skl|art|b_)[A-Za-z0-9_/\-\.]*"
    r"|[A-Za-z0-9_\-\.]+/[A-Za-z0-9_/\-\.]+"
    r"|(?:EV|TK|QS|QT|LP|ST|BT|MP|SE|BGM|VO|SYS|UI|MSG|ACT|ANI|CHR|NPC|MAP|CAM|EFF)_[A-Za-z0-9_]+"
    r")$"
)


def _is_scp_technical_string(s: str) -> bool:
    """Возвращает True, если строка из #scp является служебным тегом/ID движка (анимация, мимика, ассет)."""
    if not s:
        return True
    st = s.strip()
    if not st or has_cyrillic(st):
        return False
    if _SCP_TECH_RE.match(st):
        return True
    # Однословный ASCII-идентификатор без пробелов, знаков препинания и диалоговых тегов, с "_" или цифрами
    if (
        " " not in st
        and "\n" not in st
        and not any(ch in st for ch in ".!?,;:…—'\"<>")
        and any(ch.isalpha() for ch in st)
        and ("_" in st or any(ch.isdigit() for ch in st))
    ):
        return True
    return False


class EnglishReferenceStore:
    """
    Загружает оригинальные английские файлы из папки игры (все *.p3a кроме RU_MOD.p3a,
    распакованные *.dat/*.tbl и *_backup.yaml) и сопоставляет строки с русскими.
    """

    def __init__(self) -> None:
        self.sources: List[str] = []
        self.p3a_index: Dict[str, Tuple[P3AArchive, str]] = {}       # norm_path -> (P3AArchive, exact_name)
        self.p3a_tail_index: Dict[str, Tuple[P3AArchive, str]] = {}  # tail (e.g. scena/m0000.dat) -> (arc, exact)
        self.loose_files: Dict[str, Path] = {}                       # norm_path / tail -> disk Path
        self.yaml_files: Dict[str, Path] = {}                        # virtual_path -> disk Path
        self._cache: Dict[str, Dict[str, str]] = {}
        self._scp_cache: Dict[str, Dict[str, List[str]]] = {}
        self.needs_zstd: bool = False
        self.last_error: str = ""
        self.found_p3a_files: List[str] = []
        self.p3a_errors: List[str] = []

    @property
    def is_loaded(self) -> bool:
        return bool(self.p3a_index or self.loose_files or self.yaml_files)

    def clear(self) -> None:
        self.sources.clear()
        self.p3a_index.clear()
        self.p3a_tail_index.clear()
        self.loose_files.clear()
        self.yaml_files.clear()
        self._cache.clear()
        self._scp_cache.clear()
        self.needs_zstd = False
        self.last_error = ""
        self.found_p3a_files.clear()
        self.p3a_errors.clear()

    @staticmethod
    def _norm(p: str) -> str:
        return p.replace("\\", "/").lstrip("/").lower()

    def load_source(self, target: Path) -> Tuple[int, int]:
        """
        Подключает папку игры (рекурсивно ищет *.p3a кроме RU_MOD.p3a, *.yaml, а также
        распакованные .dat/.tbl) или конкретный .p3a / .yaml файл.
        Возвращает (проиндексировано_файлов_p3a_и_dat, yaml_файлов).
        """
        target = Path(target)
        p3a_added = 0
        yaml_added = 0
        self.last_error = ""

        if target.is_file():
            suf = target.suffix.lower()
            if suf == ".p3a":
                p3a_added += self._index_p3a(target)
            elif suf == ".yaml":
                self._index_yaml(target)
                yaml_added += 1
            else:
                raise ValueError("Выберите папку игры, файл .p3a или .yaml с английским оригиналом.")
        else:
            self.found_p3a_files.clear()
            self.p3a_errors.clear()
            # Ищем все .p3a (исключая RU_MOD.p3a и .bak)
            p3a_candidates = sorted(
                target.rglob("*.p3a"),
                key=lambda p: (1 if "_en" in p.stem.lower() else 0, p.name.lower()),
            )
            for p3a_file in p3a_candidates:
                low_name = p3a_file.name.lower()
                if "ru_mod" in low_name or low_name.endswith(".bak"):
                    continue
                self.found_p3a_files.append(p3a_file.name)
                try:
                    p3a_added += self._index_p3a(p3a_file)
                except Exception as exc:
                    err_txt = f"{p3a_file.name}: {exc}"
                    self.last_error = err_txt
                    self.p3a_errors.append(err_txt)
                    continue

            # Также поддерживаем распакованные script_en/*.dat и table_en/*.tbl на диске
            for sub in ("script_en", "table_en"):
                sub_dir = target / sub
                if sub_dir.is_dir():
                    for f in sub_dir.rglob("*"):
                        if f.is_file() and f.suffix.lower() in (".dat", ".tbl"):
                            rel = self._norm(str(f.relative_to(target)))
                            self.loose_files[rel] = f
                            self.loose_files[f.name.lower()] = f
                            p3a_added += 1

            # Ищем английские YAML (в т.ч. message_en_backup.yaml)
            for yfile in sorted(target.rglob("*.yaml")):
                low = yfile.name.lower()
                if "en" in low:
                    self._index_yaml(yfile)
                    yaml_added += 1

        if str(target) not in self.sources:
            self.sources.append(str(target))
        self._cache.clear()
        self._scp_cache.clear()
        return p3a_added, yaml_added

    def _index_p3a(self, p3a_path: Path) -> int:
        arc = P3AArchive(p3a_path)
        if arc.uses_zstd and not _has_zstd_backend():
            self.needs_zstd = True
        count = 0
        for m in arc.entries:
            norm = self._norm(m.name)
            if norm.endswith(".dat") or norm.endswith(".tbl"):
                self.p3a_index[norm] = (arc, m.name)
                parts = norm.split("/")
                if len(parts) >= 2:
                    self.p3a_tail_index["/".join(parts[-2:])] = (arc, m.name)
                self.p3a_tail_index[parts[-1]] = (arc, m.name)
                count += 1
        return count

    def _index_yaml(self, yaml_path: Path) -> None:
        name = yaml_path.name
        canonical = name.replace("_backup", "")
        self.yaml_files[f"multilanguage/{canonical}"] = yaml_path
        self.yaml_files[f"multilanguage/{name}"] = yaml_path

    @staticmethod
    def _assign_scp_en(entry: TextEntry, en_text: str) -> bool:
        """Присваивает английский оригинал с защитой от подстановки служебных тегов (AniEv, <#E...>) в диалоги."""
        if not en_text:
            return False
        ru_is_dlg = has_cyrillic(entry.original) or not _is_scp_technical_string(entry.original)
        if ru_is_dlg and _is_scp_technical_string(en_text):
            return False
        entry.english = en_text
        return True

    def _align_scp_function(self, ru_list: Sequence[TextEntry], en_list: Sequence[str]) -> int:
        """Выравнивает русские и английские строки строго внутри одной функции #scp."""
        matched = 0
        ru_tech = [_is_scp_technical_string(e.original) for e in ru_list]
        en_tech = [_is_scp_technical_string(s) for s in en_list]

        # 1. Быстрый путь: длина и маска технических строк полностью совпадают
        if len(ru_list) == len(en_list) and ru_tech == en_tech:
            for e, en_s in zip(ru_list, en_list):
                if self._assign_scp_en(e, en_s):
                    matched += 1
            return matched

        # 2. Число диалоговых (нетехнических) строк совпадает — сопоставляем их 1-в-1,
        # игнорируя разницу в количестве/дедупликации служебных тегов (AniEv, <#E...>)
        ru_dlg_idx = [i for i, t in enumerate(ru_tech) if not t]
        en_dlg_idx = [i for i, t in enumerate(en_tech) if not t]
        if ru_dlg_idx and len(ru_dlg_idx) == len(en_dlg_idx):
            for ri, ei in zip(ru_dlg_idx, en_dlg_idx):
                if self._assign_scp_en(ru_list[ri], en_list[ei]):
                    matched += 1
            return matched

        # 3. Запасной путь: выравнивание по якорным техническим строкам (AniEv, <#E...>) через SequenceMatcher
        ru_tok = [e.original if ru_tech[i] else "<DLG>" for i, e in enumerate(ru_list)]
        en_tok = [s if en_tech[i] else "<DLG>" for i, s in enumerate(en_list)]
        sm = difflib.SequenceMatcher(None, ru_tok, en_tok, autojunk=False)
        for tag, i1, i2, j1, j2 in sm.get_opcodes():
            if tag == "equal":
                for k in range(i2 - i1):
                    if self._assign_scp_en(ru_list[i1 + k], en_list[j1 + k]):
                        matched += 1
            elif tag == "replace":
                sub_ru = [ru_list[i] for i in range(i1, i2) if not ru_tech[i]]
                sub_en = [en_list[j] for j in range(j1, j2) if not en_tech[j]]
                for e, en_s in zip(sub_ru, sub_en):
                    if self._assign_scp_en(e, en_s):
                        matched += 1
        return matched

    def _get_scp_by_func(self, vpath: str) -> Dict[str, List[str]]:
        if vpath in self._scp_cache:
            return self._scp_cache[vpath]
        grouped: Dict[str, List[str]] = {}
        try:
            raw = self._resolve_raw(vpath)
            if raw is None:
                self.last_error = f"Файл «{vpath}» не найден среди {len(self.p3a_index)} файлов в P3A"
            else:
                for e in parse_scp_file(raw):
                    grouped.setdefault(e.func_name, []).append(e.original)
        except ZstdMissingError as exc:
            self.needs_zstd = True
            self.last_error = str(exc)
        except Exception as exc:
            self.last_error = str(exc)
        self._scp_cache[vpath] = grouped
        return grouped

    def apply_to_file(self, vpath: str, kind: str, entries: Sequence[TextEntry]) -> int:
        """Заполняет поле entry.english для всех совпавших строк файла."""
        if not self.is_loaded:
            return 0

        matched = 0
        if kind == "scp":
            en_by_func = self._get_scp_by_func(vpath)
            if not en_by_func:
                return 0
            ru_by_func: Dict[str, List[TextEntry]] = {}
            for e in entries:
                ru_by_func.setdefault(e.func_name, []).append(e)
            for fname, ru_list in ru_by_func.items():
                en_list = en_by_func.get(fname)
                if en_list:
                    matched += self._align_scp_function(ru_list, en_list)
            return matched

        lookup = self._get_lookup(vpath, kind)
        if not lookup:
            return 0
        if kind == "tbl":
            for e in entries:
                en = lookup.get(e.entry_id)
                if en is not None:
                    e.english = en
                    matched += 1
        elif kind == "yaml":
            for e in entries:
                en = lookup.get(e.context)
                if en is not None:
                    e.english = en
                    matched += 1
        return matched

    def _resolve_raw(self, vpath: str) -> Optional[bytes]:
        norm = self._norm(vpath)
        parts = norm.split("/")
        tail2 = "/".join(parts[-2:]) if len(parts) >= 2 else norm
        base = parts[-1]

        hit = self.p3a_index.get(norm) or self.p3a_tail_index.get(tail2) or self.p3a_tail_index.get(base)
        if hit is not None:
            arc, exact_name = hit
            return arc.read_file(exact_name)

        lf = self.loose_files.get(norm) or self.loose_files.get(base)
        if lf is not None and lf.is_file():
            return lf.read_bytes()
        return None

    def _get_lookup(self, vpath: str, kind: str) -> Dict[str, str]:
        if vpath in self._cache:
            return self._cache[vpath]

        result: Dict[str, str] = {}
        if kind in ("scp", "tbl"):
            try:
                raw = self._resolve_raw(vpath)
                if raw is None:
                    self.last_error = f"Файл «{vpath}» не найден среди {len(self.p3a_index)} файлов в P3A"
                else:
                    if kind == "scp":
                        for e in parse_scp_file(raw):
                            result[f"ptr::{e.first_ptr}"] = e.original
                            result[f"{e.func_name}::{e.func_seq}"] = e.original
                    else:
                        for e in parse_tbl_file(raw):
                            result[e.entry_id] = e.original
            except ZstdMissingError as exc:
                self.needs_zstd = True
                self.last_error = str(exc)
            except Exception as exc:
                self.last_error = str(exc)
        elif kind == "yaml":
            yp = self.yaml_files.get(vpath)
            if yp is not None and yp.exists():
                try:
                    for e in parse_yaml_file(yp.read_text(encoding="utf-8")):
                        result[e.context] = e.original
                except Exception as exc:
                    self.last_error = str(exc)

        self._cache[vpath] = result
        return result


# =============================================================================
# 6. Менеджер глоссария имён и терминов (GlossaryManager)
# =============================================================================

@dataclass
class GlossaryRule:
    en_term: str = ""       # Английский термин (проверяется по entry.english, если подключён)
    bad_ru: str = ""        # Неправильные RU варианты через ";" (проверяются всегда!)
    correct_ru: str = ""    # Правильный русский вариант
    gender: str = ""        # Пол персонажа: "" (не указан), "m" (муж.), "f" (жен.), "n" (нейтр.)
    note: str = ""          # Примечание / род / контекст

    def bad_variants(self) -> List[str]:
        return [x.strip() for x in self.bad_ru.split(";") if x.strip()]


class GlossaryManager:
    """Хранение, загрузка/сохранение и проверка строк по глоссарию имён и терминов."""

    def __init__(self) -> None:
        self.rules: List[GlossaryRule] = []
        self.path: Optional[Path] = None

    def load_json(self, path: Path) -> int:
        data = json.loads(Path(path).read_text(encoding="utf-8"))
        self.rules = [
            GlossaryRule(
                en_term=str(r.get("en_term", "")).strip(),
                bad_ru=str(r.get("bad_ru", "")).strip(),
                correct_ru=str(r.get("correct_ru", "")).strip(),
                gender=str(r.get("gender", "")).strip().lower(),
                note=str(r.get("note", "")).strip(),
            )
            for r in data
            if r.get("correct_ru")
        ]
        self.path = Path(path)
        return len(self.rules)

    def save_json(self, path: Path) -> int:
        payload = [
            {
                "en_term": r.en_term,
                "bad_ru": r.bad_ru,
                "correct_ru": r.correct_ru,
                "gender": r.gender,
                "note": r.note,
            }
            for r in self.rules
        ]
        Path(path).write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
        self.path = Path(path)
        return len(self.rules)

    def import_csv(self, path: Path) -> int:
        added = 0
        with open(path, "r", encoding="utf-8-sig", newline="") as f:
            reader = csv.DictReader(f)
            for row in reader:
                correct = (row.get("correct_ru") or row.get("ru") or row.get("Правильный RU") or "").strip()
                if not correct:
                    continue
                rule = GlossaryRule(
                    en_term=(row.get("en_term") or row.get("en") or row.get("EN") or "").strip(),
                    bad_ru=(row.get("bad_ru") or row.get("Неправильный RU") or "").strip(),
                    correct_ru=correct,
                    gender=(row.get("gender") or row.get("Пол") or "").strip().lower(),
                    note=(row.get("note") or row.get("Примечание") or "").strip(),
                )
                self.rules.append(rule)
                added += 1
        return added

    def export_csv(self, path: Path) -> int:
        with open(path, "w", encoding="utf-8-sig", newline="") as f:
            writer = csv.writer(f)
            writer.writerow(["en_term", "bad_ru", "correct_ru", "gender", "note"])
            for r in self.rules:
                writer.writerow([r.en_term, r.bad_ru, r.correct_ru, r.gender, r.note])
        return len(self.rules)

    def seed_from_t_name(self, t_name_entries: Sequence[TextEntry]) -> int:
        """Автоматически извлекает пары EN -> RU имён персонажей из table_en/t_name.tbl."""
        by_row: Dict[str, Dict[int, str]] = {}
        for e in t_name_entries:
            # entry_id формат: tbl_0_<row>_<col>
            parts = e.entry_id.split("_")
            if len(parts) == 4:
                row_id = parts[2]
                col = int(parts[3])
                by_row.setdefault(row_id, {})[col] = e.original

        existing_keys = {(r.en_term.lower(), r.correct_ru.lower()) for r in self.rules}
        added = 0
        for cols in by_row.values():
            en_full = cols.get(96, "").strip()
            ru_full = cols.get(88, "").strip()
            ru_short = cols.get(8, "").strip()
            ru_best = ru_full if has_cyrillic(ru_full) else (ru_short if has_cyrillic(ru_short) else "")
            if en_full and ru_best and has_cyrillic(ru_best) and not has_cyrillic(en_full):
                key = (en_full.lower(), ru_best.lower())
                if key not in existing_keys:
                    self.rules.append(
                        GlossaryRule(en_term=en_full, bad_ru="", correct_ru=ru_best, note="Имя из t_name.tbl")
                    )
                    existing_keys.add(key)
                    added += 1
        return added

    @staticmethod
    def _stem_match(term: str, text_low: str) -> bool:
        """
        Учитывает русские падежные окончания: для слов длиной >= 5 букв
        проверяет основу (без 1–2 последних букв), чтобы 'Ван Аркрайда' засчитывалось
        для 'Ван Аркрайд'.
        """
        words = [w for w in re.split(r"\s+", term.strip().lower()) if w]
        if not words:
            return True
        for w in words:
            stem = w[:-2] if len(w) >= 6 else (w[:-1] if len(w) >= 4 else w)
            if stem not in text_low:
                return False
        return True

    def _ensure_compiled(self):
        sig = tuple((r.en_term, r.bad_ru, r.correct_ru) for r in self.rules)
        if getattr(self, "_compiled_sig", None) == sig:
            return self._compiled_cache
        cache = []
        for r in self.rules:
            bads = []
            for bad in r.bad_variants():
                bl = bad.lower()
                bads.append((bad, bl, re.compile(rf"(?<!\w){re.escape(bl)}(?!\w)")))
            en_l = r.en_term.lower().strip() if r.en_term else ""
            en_re = re.compile(rf"(?<!\w){re.escape(en_l)}(?!\w)") if en_l else None
            stems = []
            if r.correct_ru:
                for w in re.split(r"\s+", r.correct_ru.strip().lower()):
                    if w:
                        stems.append(w[:-2] if len(w) >= 6 else (w[:-1] if len(w) >= 4 else w))
            cache.append((r, bads, en_l, en_re, stems))
        self._compiled_sig = sig
        self._compiled_cache = cache
        return cache

    def check_entry(self, entry: TextEntry) -> Tuple[List[GlossaryRule], List[Tuple[GlossaryRule, str]]]:
        """
        Оптимизированная проверка глоссария с предкомпиляцией и быстрым префильтром подстрок.
        """
        if not self.rules:
            return [], []

        ru_low = entry.edited.lower()
        en_low = entry.english.lower() if entry.english else ""
        relevant: List[GlossaryRule] = []
        issues: List[Tuple[GlossaryRule, str]] = []

        for r, bads, en_l, en_re, stems in self._ensure_compiled():
            is_rel = False
            bad_found = None
            for bad, bl, bre in bads:
                if bl in ru_low and bre.search(ru_low):
                    bad_found = bad
                    break

            if bad_found:
                is_rel = True
                issues.append((r, f"найдено «{bad_found}» → нужно «{r.correct_ru}»"))
            elif en_l and en_low and en_l in en_low and en_re is not None and en_re.search(en_low):
                is_rel = True
                if stems and not all(st in ru_low for st in stems):
                    issues.append((r, f"в EN есть «{r.en_term}» → ожидается «{r.correct_ru}»"))
            elif stems and all(st in ru_low for st in stems):
                is_rel = True

            if is_rel:
                relevant.append(r)

        return relevant, issues


# =============================================================================
# 7. Хронологический индекс глав, сюжета и NPC (ChronologyIndex)
# =============================================================================

CHAPTER_DEFS: List[Tuple[str, str, str]] = [
    ("00_PROLOGUE", "EV_00", "00. Пролог — Багровый рёв"),
    ("00B_OVERTURE", "EV_00B", "00B. Увертюра — Мархен Гарден"),
    ("01A_ACT1A", "EV_01A", "01A. Акт I-A — Мессельдам"),
    ("01B_ACT1B", "EV_01B", "01B. Акт I-B — Столица (Временные Спригганы)"),
    ("02A_ACT2A", "EV_02A", "02A. Акт II-A — Лэнгпорт (Хаос в Хэйюэ)"),
    ("02B_ACT2B", "EV_02B", "02B. Акт II-B — Столица (Школьный фестиваль)"),
    ("02X_FRAGMENT", "EV_02X", "02X. Фрагмент — Остров Немез"),
    ("03A_ACT3A", "EV_03A", "03A. Акт III-A — Хэйюэ"),
    ("03B_ACT3B", "EV_03B", "03B. Акт III-B — Гонка Z1"),
    ("03C_ACT3C", "EV_03C", "03C. Акт III-C — Охота вне закона"),
    ("03D_ACT3D", "EV_03D", "03D. Акт III-D — Штурм Круга / MK"),
    ("03E_ACT3E", "EV_03E", "03E. Акт III-E — Переворот"),
    ("03F_ACT3F", "EV_03F", "03F. Акт III-F — Мастер Сада"),
    ("04_FINALE", "EV_04", "04. Финал"),
    ("05_QUESTS", "QS", "Квесты 4SPG (QS)"),
    ("06_CONNECT", "CN", "События связей (Connect)"),
    ("07_SUB", "SB", "Дополнительные сцены (Sub)"),
    ("08_MINIGAME", "EV_MG", "Мини-игры и Мархен Гарден"),
    ("09_OTHER_EV", "EV_", "Прочие сюжетные события"),
]


@dataclass
class StorySceneNode:
    chapter_key: str
    chapter_title: str
    sort_order: int
    func_name: str
    vpath: str
    map_label: str
    description: str


@dataclass
class NpcDialogNode:
    location_key: str
    location_title: str
    location_order: int
    npc_func: str
    npc_display: str
    vpath: str


def _classify_story_chapter(func_name: str) -> Optional[Tuple[str, str]]:
    u = func_name.upper()
    if any(t in u for t in ("TEST", "DEBUG", "VISUALTEST")):
        return None
    # Точный порядок проверки: сначала EV_00B до EV_00, EV_MG до EV_
    for key, pref, title in CHAPTER_DEFS:
        if pref == "EV_00":
            if u.startswith("EV_00_") and not u.startswith("EV_00B_"):
                return key, title
        elif pref == "CN":
            if u.startswith("CN_") or u.startswith("CE_") or u.startswith("CONNECT_"):
                return key, title
        elif pref == "EV_":
            if u.startswith("EV_") and not u.startswith("EV_MAPJUMP"):
                return key, title
        else:
            if u.startswith(pref + "_") or (pref in ("QS", "SB") and u.startswith(pref)):
                return key, title
    return None


def _location_sort_key(map_code: str) -> Tuple[int, str]:
    """Сортирует локации в естественном порядке посещения по сюжету."""
    low = map_code.lower()
    if low.startswith("c0"):
        return (10, low)   # Столица Эдит (Старый город, Риверсайд и т.д.)
    if low.startswith("c1") or low.startswith("c2"):
        return (15, low)   # Другие районы Эдита
    if low.startswith("t6"):
        return (20, low)   # Мессельдам (Акт I-A)
    if low.startswith("t1") or low.startswith("t0"):
        return (30, low)   # Лэнгпорт (Акт II-A)
    if low.startswith("l"):
        return (40, low)   # Остров Немез (Фрагмент)
    if low.startswith("d"):
        return (50, low)   # Подземелья
    if low.startswith("m"):
        return (60, low)   # Мархен Гарден / особые карты
    if low.startswith("e") or low.startswith("g"):
        return (70, low)   # Событийные / особые зоны
    return (90, low)


# =============================================================================
# 8. Менеджер проекта (TranslationProject)
# =============================================================================

@dataclass
class ManagedFile:
    virtual_path: str
    kind: str               # "scp" | "tbl" | "yaml"
    category: str
    disk_path: Optional[Path] = None
    entries: Optional[List[TextEntry]] = None
    raw_bytes: Optional[bytes] = None
    raw_text: Optional[str] = None

    def modified_count(self) -> int:
        if not self.entries:
            return 0
        return sum(1 for e in self.entries if e.is_modified)

    def reviewed_count(self) -> int:
        if not self.entries:
            return 0
        return sum(1 for e in self.entries if e.reviewed)


class TranslationProject:
    """Объединяет RU_MOD.p3a, multilanguage/*.yaml, английский оригинал, глоссарий и хронологию."""

    def __init__(self) -> None:
        self.root_dir: Optional[Path] = None
        self.p3a: Optional[P3AArchive] = None
        self.files: Dict[str, ManagedFile] = {}
        self.ordered_paths: List[str] = []
        self.en_store = EnglishReferenceStore()
        self.glossary = GlossaryManager()
        self.game_font = GameFontManager()

        # Метаданные из таблиц игры
        self.place_names: Dict[str, str] = {}               # 'c0000' -> 'Эдит - Старый Город'
        self.event_meta: Dict[str, Tuple[int, str]] = {}    # 'EV_00_03_00' -> (order, desc)

        # Хронологические индексы (строятся один раз при открытии)
        self.story_scenes: List[StorySceneNode] = []
        self.npc_dialogs: List[NpcDialogNode] = []
        self.chronology_ready: bool = False

        # Кэш количества строк (всего, с кириллицей) по всем файлам проекта для общего % вычитки
        self.file_entry_counts: Dict[str, Tuple[int, int]] = {}
        # Сохранённые между запусками отметки «✓ Проверено» и «★ Закладка» (vpath -> set of progress keys)
        self.saved_reviewed: Dict[str, Set[str]] = {}
        self.saved_bookmarked: Dict[str, Set[str]] = {}
        self.saved_ai_edited: Dict[str, Set[str]] = {}
        # Кэш вычитки для ещё не открытых файлов: vpath -> (rev_all, rev_cyr, done_funcs, file_all_done)
        self.file_review_cache: Dict[str, Tuple[int, int, Set[str], bool]] = {}
        self.file_ai_cache: Dict[str, Tuple[int, int]] = {}
        self.totals_ready: bool = False

    @staticmethod
    def _classify(vpath: str, kind: str) -> str:
        if kind == "yaml":
            return "Интерфейс и настройки (YAML)"
        if kind == "tbl":
            return "Таблицы игры (table_en)"
        low = vpath.lower()
        if low.startswith("script_en/scena/"):
            return "Сюжет и диалоги (scena)"
        if low.startswith("script_en/ai/") or low.startswith("script_en/battle/"):
            return "Бои и ИИ (ai / battle)"
        if low.startswith("script_en/cutscene/"):
            return "Катсцены (cutscene)"
        if low.startswith("script_en/minigame/"):
            return "Мини-игры (minigame)"
        return "Прочие скрипты (ani / др.)"

    def open_path(self, target: Path) -> Tuple[int, int, int]:
        target = Path(target)
        self.files.clear()
        self.ordered_paths.clear()
        self.p3a = None
        self.place_names.clear()
        self.event_meta.clear()
        self.story_scenes.clear()
        self.npc_dialogs.clear()
        self.chronology_ready = False
        self.file_entry_counts.clear()
        self.file_review_cache.clear()
        self.file_ai_cache.clear()
        self.totals_ready = False
        self.root_dir = target if target.is_dir() else target.parent

        p3a_path: Optional[Path] = None
        yaml_paths: List[Path] = []
        backup_yamls: List[Path] = []

        if target.is_file():
            if target.suffix.lower() == ".p3a":
                p3a_path = target
                cand_multi = target.parent.parent / "multilanguage"
                if cand_multi.is_dir():
                    for p in sorted(cand_multi.glob("*.yaml")):
                        if "backup" in p.name.lower():
                            backup_yamls.append(p)
                        else:
                            yaml_paths.append(p)
            elif target.suffix.lower() == ".yaml":
                yaml_paths = [target]
            else:
                raise ValueError("Выберите файл RU_MOD.p3a, .yaml или папку русификатора.")
        else:
            for cand in [target / "mods" / "RU_MOD.p3a", target / "RU_MOD.p3a"]:
                if cand.is_file():
                    p3a_path = cand
                    break
            if p3a_path is None:
                found_p3a = list(target.rglob("*.p3a"))
                if found_p3a:
                    p3a_path = found_p3a[0]
            for cand_dir in [target / "multilanguage", target]:
                if cand_dir.is_dir():
                    all_y = sorted(cand_dir.glob("*.yaml"))
                    if all_y:
                        for p in all_y:
                            if "backup" in p.name.lower():
                                backup_yamls.append(p)
                            else:
                                yaml_paths.append(p)
                        break

        n_dat = n_tbl = n_yaml = 0
        self.game_font.reset()
        if p3a_path is not None:
            self.p3a = P3AArchive(p3a_path)
            self.game_font.load_from_p3a(self.p3a)
            for meta in self.p3a.entries:
                low = meta.name.lower()
                if low.endswith(".dat"):
                    self.files[meta.name] = ManagedFile(
                        virtual_path=meta.name,
                        kind="scp",
                        category=self._classify(meta.name, "scp"),
                    )
                    n_dat += 1
                elif low.endswith(".tbl"):
                    self.files[meta.name] = ManagedFile(
                        virtual_path=meta.name,
                        kind="tbl",
                        category=self._classify(meta.name, "tbl"),
                    )
                    n_tbl += 1

        for yp in yaml_paths:
            vpath = f"multilanguage/{yp.name}"
            self.files[vpath] = ManagedFile(
                virtual_path=vpath,
                kind="yaml",
                category=self._classify(vpath, "yaml"),
                disk_path=yp,
            )
            n_yaml += 1

        # Автоподключение message_en_backup.yaml как EN-оригинала для YAML
        for by in backup_yamls:
            try:
                self.en_store.load_source(by)
            except Exception:
                pass

        # Автозагрузка glossary.json если лежит рядом с проектом
        if self.root_dir:
            gpath = self.root_dir / "daybreak2_glossary.json"
            if gpath.is_file():
                try:
                    self.glossary.load_json(gpath)
                except Exception:
                    pass

        self.ordered_paths = sorted(self.files.keys())
        if not self.files:
            raise ValueError("В указанном месте не найдены файлы RU_MOD.p3a или *.yaml.")

        self._load_game_metadata()
        return n_dat, n_tbl, n_yaml

    def _load_game_metadata(self) -> None:
        """Читает названия локаций (t_place.tbl) и хронологию событий (t_evtable.tbl)."""
        if self.p3a is None:
            return

        # 1. t_place.tbl -> map_code -> русское название локации
        if "table_en/t_place.tbl" in self.p3a.entry_map:
            try:
                entries = parse_tbl_file(self.p3a.read_file("table_en/t_place.tbl"))
                by_row: Dict[str, Dict[int, str]] = {}
                for e in entries:
                    parts = e.entry_id.split("_")
                    if len(parts) == 4:
                        by_row.setdefault(parts[2], {})[int(parts[3])] = e.original
                for cols in by_row.values():
                    code = cols.get(8, "").strip().lower()
                    name = cols.get(80, "").strip()
                    if code and name and code not in self.place_names:
                        self.place_names[code] = name
            except Exception:
                pass

        # 2. t_evtable.tbl -> event_func -> (chronological_row_index, description)
        if "table_en/t_evtable.tbl" in self.p3a.entry_map:
            try:
                raw = self.p3a.read_file("table_en/t_evtable.tbl")
                _, hcount = struct.unpack_from("<4sI", raw, 0)
                pos = 8
                for _ in range(hcount):
                    hname = raw[pos : pos + 64].split(b"\x00", 1)[0].decode("utf-8", errors="replace")
                    _, doff, rlen, rcnt = struct.unpack_from("<IIII", raw, pos + 64)
                    pos += 80
                    if hname == "EventTableData" and rlen >= 64:
                        for r in range(rcnt):
                            row_off = doff + r * rlen
                            ev_off = struct.unpack_from("<Q", raw, row_off + 8)[0]
                            desc_off = struct.unpack_from("<Q", raw, row_off + 32)[0]
                            ev_name = _is_clean_utf8_string(raw, ev_off) or ""
                            ev_desc = _is_clean_utf8_string(raw, desc_off) or ""
                            if ev_name and ev_name not in self.event_meta:
                                self.event_meta[ev_name] = (r, ev_desc)
            except Exception:
                pass

    def build_chronology_index(self, progress_cb=None) -> Tuple[int, int]:
        """
        Сканирует все сценарии script_en/scena/*.dat и строит:
          - story_scenes: сюжетные сцены по главам и хронологии
          - npc_dialogs: диалоги с NPC (TK_*) по локациям и хронологии
        """
        self.story_scenes.clear()
        self.npc_dialogs.clear()
        if self.p3a is None:
            self.chronology_ready = True
            return 0, 0

        scena_paths = [p for p in self.ordered_paths if p.startswith("script_en/scena/") and p.endswith(".dat")]
        total = len(scena_paths)

        seen_story: Set[Tuple[str, str]] = set()
        seen_npc: Set[Tuple[str, str]] = set()

        for idx, vpath in enumerate(scena_paths):
            if progress_cb and idx % 10 == 0:
                progress_cb(idx, total, vpath)
            stem = Path(vpath).stem.lower()
            if stem in ("debug", "personaltemplate2") or (stem.startswith("a") and len(stem) >= 2 and stem[1].isdigit()):
                continue

            base_map = stem.replace("_ev", "")
            place_ru = self.place_names.get(base_map, "")
            map_label = f"{place_ru} ({base_map})" if place_ru else base_map

            try:
                raw = self.p3a.read_file(vpath)
                funcs, funcs_with_text = _fast_scp_cyrillic_funcs(raw)
            except Exception:
                continue

            for _, fname in funcs:
                if not fname or fname not in funcs_with_text:
                    continue

                # 1) Сюжетные события (EV_*, QS*, CN*, SB*)
                chap = _classify_story_chapter(fname)
                if chap is not None:
                    ckey, ctitle = chap
                    if (vpath, fname) not in seen_story:
                        seen_story.add((vpath, fname))
                        order_idx, desc = self.event_meta.get(fname, (999999, ""))
                        self.story_scenes.append(
                            StorySceneNode(
                                chapter_key=ckey,
                                chapter_title=ctitle,
                                sort_order=order_idx,
                                func_name=fname,
                                vpath=vpath,
                                map_label=map_label,
                                description=desc,
                            )
                        )
                    continue

                # 2) Диалоги с NPC (TK_*, кроме технических TK_npc_setting_*)
                if fname.startswith("TK_") and not fname.lower().startswith("tk_npc_setting"):
                    if (vpath, fname) not in seen_npc:
                        seen_npc.add((vpath, fname))
                        npc_clean = fname[3:].replace("_", " ").strip()
                        loc_order, _ = _location_sort_key(base_map)
                        self.npc_dialogs.append(
                            NpcDialogNode(
                                location_key=base_map,
                                location_title=map_label,
                                location_order=loc_order,
                                npc_func=fname,
                                npc_display=npc_clean or fname,
                                vpath=vpath,
                            )
                        )

        # Сортируем сюжет: по порядку глав -> номер из t_evtable -> имя функции
        chap_rank = {k: i for i, (k, _, _) in enumerate(CHAPTER_DEFS)}
        self.story_scenes.sort(
            key=lambda n: (chap_rank.get(n.chapter_key, 99), n.sort_order, n.func_name)
        )
        # Сортируем NPC: по порядку локаций -> код карты -> имя NPC
        self.npc_dialogs.sort(
            key=lambda n: (n.location_order, n.location_key, n.npc_func)
        )
        self.chronology_ready = True
        if progress_cb:
            progress_cb(total, total, "Готово")
        return len(self.story_scenes), len(self.npc_dialogs)

    def connect_english_source(self, target: Path) -> Tuple[int, int]:
        n_p3a, n_yaml = self.en_store.load_source(target)
        # Обновляем уже загруженные файлы
        for vpath, mf in self.files.items():
            if mf.entries is not None:
                self.en_store.apply_to_file(vpath, mf.kind, mf.entries)
        return n_p3a, n_yaml

    def ensure_loaded(self, vpath: str) -> ManagedFile:
        mf = self.files[vpath]
        if mf.entries is not None:
            return mf

        if mf.kind in ("scp", "tbl"):
            assert self.p3a is not None
            raw = self.p3a.read_file(vpath)
            mf.raw_bytes = raw
            mf.entries = parse_scp_file(raw) if mf.kind == "scp" else parse_tbl_file(raw)
        elif mf.kind == "yaml":
            assert mf.disk_path is not None
            text = mf.disk_path.read_text(encoding="utf-8")
            mf.raw_text = text
            mf.entries = parse_yaml_file(text)

        if mf.entries is not None:
            saved_r = self.saved_reviewed.get(vpath)
            saved_b = self.saved_bookmarked.get(vpath)
            saved_a = self.saved_ai_edited.get(vpath)
            if saved_r or saved_b or saved_a:
                for e in mf.entries:
                    pk = entry_progress_key(mf.kind, e)
                    if saved_r and (pk in saved_r or e.entry_id in saved_r):
                        e.reviewed = True
                    if saved_b and (pk in saved_b or e.entry_id in saved_b):
                        e.bookmarked = True
                    if saved_a and (pk in saved_a or e.entry_id in saved_a) and not e.reviewed:
                        e.ai_edited = True
            cyr_cnt = sum(1 for e in mf.entries if has_cyrillic(e.original) or has_cyrillic(e.edited))
            self.file_entry_counts[vpath] = (len(mf.entries), cyr_cnt)
        if self.en_store.is_loaded and mf.entries is not None:
            self.en_store.apply_to_file(vpath, mf.kind, mf.entries)
        return mf

    def load_progress_state(self, progress_path: Optional[Path] = None) -> int:
        """Загружает сохранённые отметки «✓ Проверено» и «★ Закладка» с диска и применяет их к уже открытым файлам."""
        self.saved_reviewed.clear()
        self.saved_bookmarked.clear()
        self.saved_ai_edited.clear()
        candidates = [progress_path] if progress_path is not None else [
            _get_progress_store_path(),
            Path.home() / ".daybreak2_ru_editor_progress.json",
        ]
        data = None
        for p in candidates:
            if p is not None and p.is_file():
                try:
                    raw = json.loads(p.read_text(encoding="utf-8"))
                    if isinstance(raw, dict):
                        data = raw
                        break
                except Exception:
                    continue
        if not data:
            return 0

        rev_map = data.get("reviewed", {})
        bm_map = data.get("bookmarked", {})
        ai_map = data.get("ai_edited", {})
        total_keys = 0
        if isinstance(rev_map, dict):
            for vp, keys in rev_map.items():
                if isinstance(keys, list) and keys:
                    s = {str(k) for k in keys}
                    self.saved_reviewed[vp] = s
                    total_keys += len(s)
        if isinstance(bm_map, dict):
            for vp, keys in bm_map.items():
                if isinstance(keys, list) and keys:
                    self.saved_bookmarked[vp] = {str(k) for k in keys}
        if isinstance(ai_map, dict):
            for vp, keys in ai_map.items():
                if isinstance(keys, list) and keys:
                    self.saved_ai_edited[vp] = {str(k) for k in keys}

        # Применяем сразу к уже загруженным в память файлам
        for vp, mf in self.files.items():
            if mf.entries is None:
                continue
            sr = self.saved_reviewed.get(vp)
            sb = self.saved_bookmarked.get(vp)
            sa = self.saved_ai_edited.get(vp)
            if not sr and not sb and not sa:
                continue
            for e in mf.entries:
                pk = entry_progress_key(mf.kind, e)
                if sr and (pk in sr or e.entry_id in sr):
                    e.reviewed = True
                if sb and (pk in sb or e.entry_id in sb):
                    e.bookmarked = True
                if sa and (pk in sa or e.entry_id in sa) and not e.reviewed:
                    e.ai_edited = True
        return total_keys

    def save_progress_state(self, progress_path: Optional[Path] = None) -> int:
        """Сохраняет все отметки «✓ Проверено» и «★ Закладка» на диск (сохраняя прогресс и для не открытых файлов)."""
        for vp, mf in self.files.items():
            if mf.entries is None:
                continue
            r_keys = {entry_progress_key(mf.kind, e) for e in mf.entries if e.reviewed}
            b_keys = {entry_progress_key(mf.kind, e) for e in mf.entries if e.bookmarked}
            a_keys = {entry_progress_key(mf.kind, e) for e in mf.entries if e.ai_edited and not e.reviewed}
            if r_keys:
                self.saved_reviewed[vp] = r_keys
            else:
                self.saved_reviewed.pop(vp, None)
            if b_keys:
                self.saved_bookmarked[vp] = b_keys
            else:
                self.saved_bookmarked.pop(vp, None)
            if a_keys:
                self.saved_ai_edited[vp] = a_keys
            else:
                self.saved_ai_edited.pop(vp, None)

        payload = {
            "format": "daybreak2_ru_editor_progress_v1",
            "saved_at": time.strftime("%Y-%m-%d %H:%M:%S"),
            "reviewed": {vp: sorted(keys) for vp, keys in self.saved_reviewed.items() if keys},
            "bookmarked": {vp: sorted(keys) for vp, keys in self.saved_bookmarked.items() if keys},
            "ai_edited": {vp: sorted(keys) for vp, keys in self.saved_ai_edited.items() if keys},
        }
        txt = json.dumps(payload, ensure_ascii=False, separators=(",", ":"))
        targets = [progress_path] if progress_path is not None else [
            _get_progress_store_path(),
            Path.home() / ".daybreak2_ru_editor_progress.json",
        ]
        for p in targets:
            if p is None:
                continue
            try:
                tmp = p.with_suffix(p.suffix + ".tmp")
                tmp.write_text(txt, encoding="utf-8")
                tmp.replace(p)
                return sum(len(v) for v in self.saved_reviewed.values())
            except Exception:
                continue
        return 0

    def compute_all_file_counts(self) -> Tuple[int, int]:
        """Быстро подсчитывает (всего_строк, строк_с_кириллицей) и кэш вычитки по всем файлам без удержания их в памяти."""
        tot_all = 0
        tot_cyr = 0
        for vpath in list(self.ordered_paths):
            mf = self.files.get(vpath)
            if mf is None:
                continue
            if mf.entries is not None:
                c_all = len(mf.entries)
                c_cyr = sum(1 for e in mf.entries if has_cyrillic(e.original) or has_cyrillic(e.edited))
            else:
                try:
                    if mf.kind == "scp" and self.p3a is not None:
                        entries = parse_scp_file(self.p3a.read_file(vpath))
                    elif mf.kind == "tbl" and self.p3a is not None:
                        entries = parse_tbl_file(self.p3a.read_file(vpath))
                    elif mf.kind == "yaml" and mf.disk_path is not None:
                        entries = parse_yaml_file(mf.disk_path.read_text(encoding="utf-8"))
                    else:
                        entries = []
                    c_all = len(entries)
                    c_cyr = 0
                    saved_r = self.saved_reviewed.get(vpath)
                    saved_a = self.saved_ai_edited.get(vpath)
                    r_all = 0
                    r_cyr = 0
                    a_all = 0
                    a_cyr = 0
                    func_tot_cyr: Dict[str, int] = {}
                    func_rev_cyr: Dict[str, int] = {}
                    func_tot_all: Dict[str, int] = {}
                    func_rev_all: Dict[str, int] = {}
                    for e in entries:
                        is_c = has_cyrillic(e.original)
                        pk = entry_progress_key(mf.kind, e)
                        is_rev = bool(saved_r and (pk in saved_r or e.entry_id in saved_r))
                        is_ai = bool((not is_rev) and saved_a and (pk in saved_a or e.entry_id in saved_a))
                        if is_c:
                            c_cyr += 1
                        if is_rev:
                            r_all += 1
                            if is_c:
                                r_cyr += 1
                        elif is_ai:
                            a_all += 1
                            if is_c:
                                a_cyr += 1
                        if saved_r and mf.kind == "scp" and e.func_name:
                            fn = e.func_name
                            func_tot_all[fn] = func_tot_all.get(fn, 0) + 1
                            if is_rev:
                                func_rev_all[fn] = func_rev_all.get(fn, 0) + 1
                            if is_c:
                                func_tot_cyr[fn] = func_tot_cyr.get(fn, 0) + 1
                                if is_rev:
                                    func_rev_cyr[fn] = func_rev_cyr.get(fn, 0) + 1
                    if saved_r:
                        done_funcs: Set[str] = set()
                        for fn, ft in func_tot_all.items():
                            ct = func_tot_cyr.get(fn, 0)
                            if ct > 0:
                                if func_rev_cyr.get(fn, 0) >= ct:
                                    done_funcs.add(fn)
                            elif ft > 0 and func_rev_all.get(fn, 0) >= ft:
                                done_funcs.add(fn)
                        file_done = (c_cyr > 0 and r_cyr >= c_cyr) or (c_cyr == 0 and c_all > 0 and r_all >= c_all)
                        self.file_review_cache[vpath] = (r_all, r_cyr, done_funcs, file_done)
                    if saved_a:
                        self.file_ai_cache[vpath] = (a_all, a_cyr)
                except Exception:
                    c_all, c_cyr = 0, 0
            self.file_entry_counts[vpath] = (c_all, c_cyr)
            tot_all += c_all
            tot_cyr += c_cyr
        self.totals_ready = True
        return tot_all, tot_cyr

    def overall_review_stats(self) -> Tuple[int, int, int, int, bool]:
        """Возвращает (вычитано_всего, всего_строк, вычитано_кир, всего_кир, подсчет_завершен) по всем файлам."""
        rev_all = 0
        tot_all = 0
        rev_cyr = 0
        tot_cyr = 0
        for vpath, mf in self.files.items():
            if mf.entries is not None:
                c_all = len(mf.entries)
                c_cyr = 0
                r_all = 0
                r_cyr = 0
                for e in mf.entries:
                    is_c = has_cyrillic(e.original) or has_cyrillic(e.edited)
                    if e.reviewed:
                        r_all += 1
                    if is_c:
                        c_cyr += 1
                        if e.reviewed:
                            r_cyr += 1
                self.file_entry_counts[vpath] = (c_all, c_cyr)
                tot_all += c_all
                tot_cyr += c_cyr
                rev_all += r_all
                rev_cyr += r_cyr
            elif vpath in self.file_entry_counts:
                c_all, c_cyr = self.file_entry_counts[vpath]
                tot_all += c_all
                tot_cyr += c_cyr
                rc = self.file_review_cache.get(vpath)
                if rc is not None:
                    rev_all += rc[0]
                    rev_cyr += rc[1]
        return rev_all, tot_all, rev_cyr, tot_cyr, self.totals_ready

    def overall_ai_stats(self) -> Tuple[int, int]:
        """Возвращает (отмечено_ИИ_всего, отмечено_ИИ_кир) по всем файлам."""
        ai_all = 0
        ai_cyr = 0
        for vpath, mf in self.files.items():
            if mf.entries is not None:
                a_all = 0
                a_cyr = 0
                for e in mf.entries:
                    if e.ai_edited and not e.reviewed:
                        a_all += 1
                        if has_cyrillic(e.original) or has_cyrillic(e.edited):
                            a_cyr += 1
                self.file_ai_cache[vpath] = (a_all, a_cyr)
                ai_all += a_all
                ai_cyr += a_cyr
            else:
                ac = self.file_ai_cache.get(vpath)
                if ac is not None:
                    ai_all += ac[0]
                    ai_cyr += ac[1]
                else:
                    sa = self.saved_ai_edited.get(vpath)
                    if sa:
                        sr = self.saved_reviewed.get(vpath)
                        cnt = len(sa - sr) if sr else len(sa)
                        ai_all += cnt
                        ai_cyr += cnt
        return ai_all, ai_cyr

    def total_modified_entries(self) -> int:
        return sum(mf.modified_count() for mf in self.files.values() if mf.entries is not None)

    def total_reviewed_entries(self) -> int:
        return sum(mf.reviewed_count() for mf in self.files.values() if mf.entries is not None)

    def modified_files_list(self) -> List[ManagedFile]:
        return [mf for mf in self.files.values() if mf.entries is not None and mf.modified_count() > 0]

    def batch_replace_symbols(
        self,
        pairs: Sequence[Tuple[str, str]],
        protect_tags: bool = True,
        dry_run: bool = False,
        progress_cb=None,
    ) -> Tuple[int, int, int, List[Tuple[str, TextEntry, str]]]:
        """
        Массовая замена символов/пар по всем файлам русификатора (.dat, .tbl, .yaml).
        Возвращает: (всего_замен, изменено_строк, изменено_файлов, примеры_до_2000).
        """
        total_hits = 0
        changed_entries = 0
        changed_files = 0
        samples: List[Tuple[str, TextEntry, str]] = []
        total = len(self.ordered_paths)

        for idx, vpath in enumerate(self.ordered_paths):
            if progress_cb and idx % 30 == 0:
                progress_cb(idx, total, vpath)
            mf = self.ensure_loaded(vpath)
            assert mf.entries is not None
            file_changed = False
            for e in mf.entries:
                new_val, hits = replace_symbols_in_text(e.edited, pairs, protect_tags=protect_tags)
                if hits > 0 and new_val != e.edited:
                    total_hits += hits
                    changed_entries += 1
                    file_changed = True
                    if len(samples) < 2000:
                        samples.append((vpath, e, new_val))
                    if not dry_run:
                        e.edited = new_val
            if file_changed:
                changed_files += 1

        if progress_cb:
            progress_cb(total, total, "Готово")
        return total_hits, changed_entries, changed_files, samples

    def batch_apply_inline_font_size(
        self,
        scope: str,
        size_px: Optional[int],
        current_vpath: Optional[str] = None,
        current_entry: Optional[TextEntry] = None,
    ) -> Tuple[int, int]:
        """
        Массово ставит, меняет или удаляет игровой тег <sNN> только в выбранной области:
          - 'books': только тексты книг и газет (table_en/t_books.tbl -> BooksText, 82 стр.)
          - 'current_file': все текстовые строки текущего открытого файла (пропуская короткие тех. ID)
          - 'current_entry': только текущая строка
        Возвращает: (изменено_строк, всего_проверено).
        """
        changed = 0
        checked = 0

        if scope == "current_entry":
            if current_entry is None:
                return 0, 0
            checked = 1
            new_val = set_inline_font_size(current_entry.edited, size_px)
            if new_val != current_entry.edited:
                current_entry.edited = new_val
                changed = 1
            return changed, checked

        if scope == "books":
            target_vp = next((vp for vp in self.ordered_paths if vp.lower().endswith("t_books.tbl")), None)
            if not target_vp:
                return 0, 0
            mf = self.ensure_loaded(target_vp)
            if not mf.entries:
                return 0, 0
            for e in mf.entries:
                # Трогаем только основной текст страниц (BooksText), не заголовки и не ID вроде newspaper01
                if not e.context.startswith("BooksText["):
                    continue
                if not e.edited.strip():
                    continue
                checked += 1
                new_val = set_inline_font_size(e.edited, size_px)
                if new_val != e.edited:
                    e.edited = new_val
                    changed += 1
            return changed, checked

        if scope == "current_file" and current_vpath and current_vpath in self.files:
            mf = self.ensure_loaded(current_vpath)
            if not mf.entries:
                return 0, 0
            is_books = current_vpath.lower().endswith("t_books.tbl")
            for e in mf.entries:
                if is_books and not e.context.startswith("BooksText["):
                    continue
                txt = e.edited.strip()
                # Пропускаем пустые и технические латинские идентификаторы без пробелов
                if not txt or (len(txt) < 24 and " " not in txt and re.fullmatch(r"[A-Za-z0-9_./-]+", txt)):
                    continue
                checked += 1
                new_val = set_inline_font_size(e.edited, size_px)
                if new_val != e.edited:
                    e.edited = new_val
                    changed += 1
            return changed, checked

        return 0, 0


    def build_books_index(self) -> List[Tuple[str, int, str, Optional[str], List[Tuple[int, str]]]]:
        """
        Разбирает table_en/t_books.tbl и группирует все газеты и книги по изданиям:
        возвращает список (категория, book_id, название, title_entry_id, [(номер_стр, page_entry_id), ...]).
        """
        vpath = "table_en/t_books.tbl"
        if vpath not in self.files:
            return []
        try:
            mf = self.ensure_loaded(vpath)
        except Exception:
            return []
        if not mf or not mf.raw_bytes or not mf.entries:
            return []

        raw = mf.raw_bytes
        if len(raw) < 8 or raw[:4] != b"#TBL":
            return []

        by_id = {e.entry_id: e for e in mf.entries}
        _, hcount = struct.unpack_from("<4sI", raw, 0)
        pos = 8
        books_meta: Dict[int, Tuple[str, str, Optional[str]]] = {}  # book_id -> (cat, title, title_eid)
        book_order: List[int] = []
        pages_by_book: Dict[int, List[Tuple[int, str]]] = {}

        for h_idx in range(hcount):
            hname = raw[pos : pos + 64].split(b"\x00", 1)[0].decode("utf-8", errors="replace")
            _, doff, rlen, rcnt = struct.unpack_from("<IIII", raw, pos + 64)
            pos += 80
            if hname == "BooksTitle":
                for r in range(rcnt):
                    roff = doff + r * rlen
                    if roff + 4 > len(raw):
                        break
                    bid, cat_code = struct.unpack_from("<HH", raw, roff)
                    teid = f"tbl_{h_idx}_{r}_8"
                    te = by_id.get(teid)
                    title = te.edited.strip() if te else f"Издание #{bid}"
                    cat_lbl = "📰 Газеты (Тирелл Таймс)" if (cat_code == 1 or "таймс" in title.lower()) else "📘 Книги, фильмы и прочее"
                    books_meta[bid] = (cat_lbl, title, teid if te else None)
                    book_order.append(bid)
            elif hname == "BooksText":
                for r in range(rcnt):
                    roff = doff + r * rlen
                    if roff + 4 > len(raw):
                        break
                    bid, pnum = struct.unpack_from("<HH", raw, roff)
                    peid = f"tbl_{h_idx}_{r}_8"
                    if peid in by_id:
                        pages_by_book.setdefault(bid, []).append((pnum, peid))

        result: List[Tuple[str, int, str, Optional[str], List[Tuple[int, str]]]] = []
        seen_bids: Set[int] = set()
        for bid in book_order:
            seen_bids.add(bid)
            cat_lbl, title, teid = books_meta[bid]
            pages = sorted(pages_by_book.get(bid, []), key=lambda x: x[0])
            result.append((cat_lbl, bid, title, teid, pages))
        for bid, pages in sorted(pages_by_book.items()):
            if bid not in seen_bids:
                result.append(("📘 Книги, фильмы и прочее", bid, f"Книга #{bid}", None, sorted(pages, key=lambda x: x[0])))
        return result

    def batch_reflow_books(self, width: int, justify: bool = True) -> Tuple[int, int]:
        """
        Автоматически перевёрстывает все 82 страницы книг/газет (BooksText) под заданную ширину:
        убирает дубли <sNN>, склеивает старые переносы, переносит слова под width и (опционально) выравнивает по ширине.
        """
        target_vp = next((vp for vp in self.ordered_paths if vp.lower().endswith("t_books.tbl")), None)
        if not target_vp:
            return 0, 0
        mf = self.ensure_loaded(target_vp)
        if not mf.entries:
            return 0, 0
        changed = 0
        checked = 0
        for e in mf.entries:
            if not e.context.startswith("BooksText[") or not e.edited.strip():
                continue
            checked += 1
            if justify:
                new_val = align_text(e.edited, "justify", width)
            else:
                new_val = wrap_text_to_width(unwrap_paragraphs(e.edited), width)
            if new_val != e.edited:
                e.edited = new_val
                changed += 1
        return changed, checked

    def export_mod_to_folder(self, dest_dir: Path) -> List[str]:
        """
        Копирует обновлённые файлы русификатора (mods/RU_MOD.p3a, multilanguage/*.yaml,
        Readme_rus.rtf при наличии) из папки игры в выбранную отдельную папку,
        сохраняя готовую для установки структуру папок и исключая .bak / *_backup.yaml.
        """
        dest_dir = Path(dest_dir)
        dest_dir.mkdir(parents=True, exist_ok=True)
        root = self.root_dir.resolve() if self.root_dir else None

        files_to_copy: List[Tuple[Path, Path]] = []

        # 1) RU_MOD.p3a
        if self.p3a is not None and self.p3a.path.is_file():
            p3a_src = self.p3a.path.resolve()
            if root is not None:
                try:
                    rel = p3a_src.relative_to(root)
                except ValueError:
                    rel = Path("mods") / p3a_src.name
            else:
                rel = Path("mods") / p3a_src.name
            files_to_copy.append((p3a_src, dest_dir / rel))

        # 2) Активные YAML-файлы русификатора (без backup и .bak)
        seen_src: Set[Path] = {s for s, _ in files_to_copy}
        for mf in self.files.values():
            if mf.kind == "yaml" and mf.disk_path is not None and mf.disk_path.is_file():
                ysrc = mf.disk_path.resolve()
                if ysrc in seen_src or "backup" in ysrc.name.lower() or ysrc.suffix.lower() == ".bak":
                    continue
                if root is not None:
                    try:
                        rel = ysrc.relative_to(root)
                    except ValueError:
                        rel = Path("multilanguage") / ysrc.name
                else:
                    rel = Path("multilanguage") / ysrc.name
                files_to_copy.append((ysrc, dest_dir / rel))
                seen_src.add(ysrc)

        # 3) Readme_rus.rtf (если есть рядом в корне)
        if root is not None:
            readme = root / "Readme_rus.rtf"
            if readme.is_file() and readme.resolve() not in seen_src:
                files_to_copy.append((readme.resolve(), dest_dir / readme.name))
                seen_src.add(readme.resolve())

        copied_rels: List[str] = []
        for s_path, d_path in files_to_copy:
            d_path.parent.mkdir(parents=True, exist_ok=True)
            if s_path.resolve() == d_path.resolve():
                raise ValueError("Папка назначения совпадает с исходной папкой игры. Выберите другую папку.")
            shutil.copy2(s_path, d_path)
            copied_rels.append(str(d_path.relative_to(dest_dir)).replace("\\", "/"))
        return copied_rels

    def save_all(self, progress_cb=None) -> Tuple[int, int]:
        p3a_patches: Dict[str, bytes] = {}
        yaml_saved = 0

        for mf in self.modified_files_list():
            assert mf.entries is not None
            if mf.kind == "scp":
                assert mf.raw_bytes is not None
                p3a_patches[mf.virtual_path] = patch_scp_file(mf.raw_bytes, mf.entries)
            elif mf.kind == "tbl":
                assert mf.raw_bytes is not None
                p3a_patches[mf.virtual_path] = patch_tbl_file(mf.raw_bytes, mf.entries)
            elif mf.kind == "yaml":
                assert mf.raw_text is not None and mf.disk_path is not None
                bak = mf.disk_path.with_suffix(mf.disk_path.suffix + ".bak")
                if not bak.exists():
                    shutil.copy2(mf.disk_path, bak)
                patched_txt = patch_yaml_file(mf.raw_text, mf.entries)
                mf.disk_path.write_text(patched_txt, encoding="utf-8")
                mf.raw_text = patched_txt
                for e in mf.entries:
                    e.original = e.edited
                yaml_saved += 1

        if self.game_font.modified and self.p3a is not None:
            font_patches = self.game_font.build_all_patches()
            p3a_patches.update(font_patches)

        if p3a_patches and self.p3a is not None:
            self.p3a.save_with_modifications(p3a_patches, make_backup=True, progress_cb=progress_cb)
            if self.game_font.modified:
                self.game_font.load_from_p3a(self.p3a)
            for vpath, new_raw in p3a_patches.items():
                if vpath not in self.files:
                    continue
                mf = self.files[vpath]
                # Сохраняем статусы reviewed/bookmarked/ai_edited/english при перечитывании
                old_flags: Dict[str, Tuple[bool, bool, bool, str]] = {}
                if mf.entries:
                    for e in mf.entries:
                        old_flags[f"{e.func_name}::{e.func_seq}" if mf.kind == "scp" else e.entry_id] = (
                            e.reviewed, e.bookmarked, e.ai_edited, e.english
                        )
                mf.raw_bytes = new_raw
                mf.entries = parse_scp_file(new_raw) if mf.kind == "scp" else parse_tbl_file(new_raw)
                for e in mf.entries:
                    k = f"{e.func_name}::{e.func_seq}" if mf.kind == "scp" else e.entry_id
                    if k in old_flags:
                        e.reviewed, e.bookmarked, e.ai_edited, e.english = old_flags[k]

        return len(p3a_patches), yaml_saved

    # --- Сессия проекта (.d2proj.json) с поддержкой правок, вычитки и закладок ---

    def save_session(self, out_file: Path) -> int:
        edits: Dict[str, Dict[str, str]] = {}
        reviewed: Dict[str, List[str]] = {}
        bookmarked: Dict[str, List[str]] = {}
        ai_edited: Dict[str, List[str]] = {}
        count = 0
        for mf in self.files.values():
            if mf.entries is None:
                continue
            fe = {e.entry_id: e.edited for e in mf.entries if e.is_modified}
            fr = [e.entry_id for e in mf.entries if e.reviewed]
            fb = [e.entry_id for e in mf.entries if e.bookmarked]
            fa = [e.entry_id for e in mf.entries if e.ai_edited and not e.reviewed]
            if fe:
                edits[mf.virtual_path] = fe
                count += len(fe)
            if fr:
                reviewed[mf.virtual_path] = fr
            if fb:
                bookmarked[mf.virtual_path] = fb
            if fa:
                ai_edited[mf.virtual_path] = fa

        payload = {
            "format": "daybreak2_ru_editor_session_v2",
            "saved_at": time.strftime("%Y-%m-%d %H:%M:%S"),
            "edits": edits,
            "reviewed": reviewed,
            "bookmarked": bookmarked,
            "ai_edited": ai_edited,
        }
        Path(out_file).write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
        return count

    def load_session(self, in_file: Path) -> int:
        payload = json.loads(Path(in_file).read_text(encoding="utf-8"))
        edits: Dict[str, Dict[str, str]] = payload.get("edits", {})
        reviewed: Dict[str, List[str]] = payload.get("reviewed", {})
        bookmarked: Dict[str, List[str]] = payload.get("bookmarked", {})
        ai_edited: Dict[str, List[str]] = payload.get("ai_edited", {})
        applied = 0

        all_vpaths = set(edits.keys()) | set(reviewed.keys()) | set(bookmarked.keys()) | set(ai_edited.keys())
        for vpath in all_vpaths:
            if vpath not in self.files:
                continue
            mf = self.ensure_loaded(vpath)
            assert mf.entries is not None
            emap = {e.entry_id: e for e in mf.entries}
            for eid, new_text in edits.get(vpath, {}).items():
                if eid in emap:
                    emap[eid].edited = new_text
                    applied += 1
            for eid in reviewed.get(vpath, []):
                if eid in emap:
                    emap[eid].reviewed = True
                    emap[eid].ai_edited = False
            for eid in bookmarked.get(vpath, []):
                if eid in emap:
                    emap[eid].bookmarked = True
            for eid in ai_edited.get(vpath, []):
                if eid in emap and not emap[eid].reviewed:
                    emap[eid].ai_edited = True
        return applied

    # --- Экспорт и импорт CSV / JSON ---

    def export_csv(self, out_file: Path, vpaths: Sequence[str], only_cyrillic: bool = True) -> int:
        rows_written = 0
        with open(out_file, "w", encoding="utf-8-sig", newline="") as f:
            writer = csv.writer(f)
            writer.writerow(["file", "entry_id", "context", "english", "original", "edited", "reviewed"])
            for vpath in vpaths:
                mf = self.ensure_loaded(vpath)
                assert mf.entries is not None
                for e in mf.entries:
                    if only_cyrillic and not has_cyrillic(e.original) and not e.is_modified:
                        continue
                    writer.writerow([vpath, e.entry_id, e.context, e.english, e.original, e.edited, "1" if e.reviewed else "0"])
                    rows_written += 1
        return rows_written

    def import_csv(self, in_file: Path) -> int:
        applied = 0
        by_file: Dict[str, Dict[str, Tuple[str, Optional[bool]]]] = {}
        with open(in_file, "r", encoding="utf-8-sig", newline="") as f:
            reader = csv.DictReader(f)
            for row in reader:
                vpath = row.get("file", "")
                eid = row.get("entry_id", "")
                edited = row.get("edited", "")
                rev_raw = row.get("reviewed")
                rev = (rev_raw == "1") if rev_raw in ("0", "1") else None
                if vpath and eid:
                    by_file.setdefault(vpath, {})[eid] = (edited, rev)

        for vpath, edits in by_file.items():
            if vpath not in self.files:
                continue
            mf = self.ensure_loaded(vpath)
            assert mf.entries is not None
            emap = {e.entry_id: e for e in mf.entries}
            for eid, (new_val, rev) in edits.items():
                if eid in emap:
                    if emap[eid].edited != new_val:
                        emap[eid].edited = new_val
                        applied += 1
                    if rev is not None:
                        emap[eid].reviewed = rev
        return applied

    def export_json(self, out_file: Path, vpaths: Sequence[str], only_cyrillic: bool = True) -> int:
        data = []
        for vpath in vpaths:
            mf = self.ensure_loaded(vpath)
            assert mf.entries is not None
            for e in mf.entries:
                if only_cyrillic and not has_cyrillic(e.original) and not e.is_modified:
                    continue
                data.append(
                    {
                        "file": vpath,
                        "entry_id": e.entry_id,
                        "context": e.context,
                        "english": e.english,
                        "original": e.original,
                        "edited": e.edited,
                        "reviewed": e.reviewed,
                    }
                )
        Path(out_file).write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")
        return len(data)

    def import_json(self, in_file: Path) -> int:
        items = json.loads(Path(in_file).read_text(encoding="utf-8"))
        by_file: Dict[str, Dict[str, Tuple[str, Optional[bool]]]] = {}
        for item in items:
            vpath = item.get("file", "")
            eid = item.get("entry_id", "")
            edited = item.get("edited", "")
            rev = item.get("reviewed") if isinstance(item.get("reviewed"), bool) else None
            if vpath and eid:
                by_file.setdefault(vpath, {})[eid] = (edited, rev)
        applied = 0
        for vpath, edits in by_file.items():
            if vpath not in self.files:
                continue
            mf = self.ensure_loaded(vpath)
            assert mf.entries is not None
            emap = {e.entry_id: e for e in mf.entries}
            for eid, (new_val, rev) in edits.items():
                if eid in emap:
                    if emap[eid].edited != new_val:
                        emap[eid].edited = new_val
                        applied += 1
                    if rev is not None:
                        emap[eid].reviewed = rev
        return applied


# =============================================================================
# 9. Графический интерфейс (Tkinter + TTK, тёмная тема, 3 вкладки, глоссарий, EN)
# =============================================================================

def _get_app_config_path() -> Path:
    """Путь к файлу настроек редактора (рядом со скриптом или в домашней папке пользователя)."""
    try:
        cand = Path(__file__).resolve().parent / "daybreak2_ru_editor_config.json"
        if cand.parent.is_dir():
            return cand
    except Exception:
        pass
    return Path.home() / ".daybreak2_ru_editor_config.json"


def load_app_config() -> Dict[str, Any]:
    cfg_path = _get_app_config_path()
    for p in (cfg_path, Path.home() / ".daybreak2_ru_editor_config.json"):
        if p.is_file():
            try:
                data = json.loads(p.read_text(encoding="utf-8"))
                if isinstance(data, dict):
                    return data
            except Exception:
                pass
    return {}


def save_app_config(cfg: Dict[str, Any]) -> None:
    payload = json.dumps(cfg, ensure_ascii=False, indent=2)
    for p in (_get_app_config_path(), Path.home() / ".daybreak2_ru_editor_config.json"):
        try:
            p.write_text(payload, encoding="utf-8")
            return
        except Exception:
            continue

# === WEB UI EDITION ===

# =============================================================================
# 9. Современный GPU-ускоренный Web-интерфейс (127.0.0.1 + режим окна Edge/Chrome)
# =============================================================================

_WEB_UI_HTML = """<!DOCTYPE html>
<html lang="ru">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>Daybreak 2 RU Editor — Редактор русификатора</title>
<style>
:root {
  --bg: #0f1117;
  --panel: #161922;
  --surface: #1e2230;
  --surface-2: #252a3a;
  --input: #0c0e14;
  --border: #2a3042;
  --fg: #e6ebf5;
  --muted: #8b95ad;
  --accent: #4c8dff;
  --accent-hover: #6aa1ff;
  --green: #38d399;
  --green-dim: rgba(56, 211, 153, 0.14);
  --yellow: #f7c948;
  --red: #ff6b78;
  --orange: #ffa24c;
  --en: #7dd3fc;
  --tag: #f5a623;
  --radius: 8px;
  --mono: 'Cascadia Code', 'JetBrains Mono', 'Consolas', monospace;
  --sans: 'Segoe UI Variable', 'Segoe UI', system-ui, -apple-system, sans-serif;
  --ed-fs: 14px;
}
* { box-sizing: border-box; margin: 0; padding: 0; }
html, body { height: 100%; overflow: hidden; background: var(--bg); color: var(--fg); font-family: var(--sans); font-size: 13px; -webkit-font-smoothing: antialiased; user-select: none; }
button, input, select, textarea { font-family: inherit; color: inherit; }
::-webkit-scrollbar { width: 8px; height: 8px; }
::-webkit-scrollbar-track { background: transparent; }
::-webkit-scrollbar-thumb { background: #31384c; border-radius: 99px; }
::-webkit-scrollbar-thumb:hover { background: #444e6b; }

/* App shell */
.app { display: flex; flex-direction: column; height: 100vh; width: 100vw; overflow: hidden; }

/* Top Header */
.topbar {
  height: 50px; flex-shrink: 0; background: var(--panel); border-bottom: 1px solid var(--border);
  display: flex; align-items: center; gap: 12px; padding: 0 14px;
}
.brand { display: flex; align-items: center; gap: 8px; font-weight: 700; font-size: 14px; letter-spacing: -0.01em; white-space: nowrap; }
.brand-dot { width: 9px; height: 9px; border-radius: 50%; background: var(--accent); box-shadow: 0 0 10px var(--accent); }

.ws-tabs { display: flex; gap: 4px; background: var(--input); padding: 4px; border-radius: 10px; border: 1px solid var(--border); }
.ws-tab {
  border: none; background: transparent; color: var(--muted); padding: 6px 13px; border-radius: 7px;
  font-size: 12.5px; font-weight: 600; cursor: pointer; transition: all .18s ease; white-space: nowrap;
}
.ws-tab:hover { color: var(--fg); background: rgba(255,255,255,.04); }
.ws-tab.active { background: var(--accent); color: #fff; box-shadow: 0 2px 10px rgba(76,141,255,.32); }

.top-spacer { flex: 1; }
.top-actions { display: flex; align-items: center; gap: 8px; }

.btn {
  border: 1px solid var(--border); background: var(--surface); color: var(--fg);
  padding: 6px 12px; border-radius: 7px; font-size: 12.5px; font-weight: 500; cursor: pointer;
  display: inline-flex; align-items: center; gap: 6px; transition: all .15s ease; white-space: nowrap;
}
.btn:hover { background: var(--surface-2); border-color: #3d4660; transform: translateY(-0.5px); }
.btn:active { transform: translateY(0); }
.btn-primary { background: var(--accent); border-color: var(--accent); color: #fff; font-weight: 600; }
.btn-primary:hover { background: var(--accent-hover); border-color: var(--accent-hover); }
.btn-green { background: var(--green); border-color: var(--green); color: #081812; font-weight: 700; }
.btn-green:hover { filter: brightness(1.08); }
.btn-sm { padding: 4px 9px; font-size: 12px; border-radius: 6px; }
.btn-ghost { background: transparent; border-color: transparent; color: var(--muted); }
.btn-ghost:hover { background: var(--surface); color: var(--fg); border-color: var(--border); }
.btn-active { background: var(--green) !important; border-color: var(--green) !important; color: #071912 !important; font-weight: 700; }
.btn-orange { background: var(--orange) !important; border-color: var(--orange) !important; color: #1b1003 !important; font-weight: 700; }

.badge { font-size: 11px; padding: 2px 7px; border-radius: 99px; background: var(--surface-2); color: var(--muted); font-weight: 600; }
.badge-green { background: var(--green-dim); color: var(--green); }

/* Workspaces */
.workspace { flex: 1; min-height: 0; display: none; overflow: hidden; animation: fadeIn .16s ease; }
.workspace.active { display: flex; }
@keyframes fadeIn { from { opacity: 0; transform: translateY(3px); } to { opacity: 1; transform: translateY(0); } }

/* Editor Workspace */
.sidebar {
  width: 330px; min-width: 220px; max-width: 560px; flex-shrink: 0;
  background: var(--panel); border-right: 1px solid var(--border);
  display: flex; flex-direction: column; overflow: hidden;
  transition: width .22s cubic-bezier(.22,1,.36,1), min-width .22s cubic-bezier(.22,1,.36,1), opacity .18s ease;
}
.sidebar.collapsed { width: 0 !important; min-width: 0 !important; border-right: none; opacity: 0; pointer-events: none; }
.sidebar.dragging { transition: none !important; }

.nav-tabs { display: grid; grid-template-columns: repeat(4, 1fr); gap: 3px; padding: 8px 8px 6px; background: var(--panel); }
.nav-tab {
  border: none; background: var(--surface); color: var(--muted); padding: 6px 4px; border-radius: 6px;
  font-size: 11.5px; font-weight: 600; cursor: pointer; transition: all .15s ease; text-align: center;
}
.nav-tab:hover { color: var(--fg); background: var(--surface-2); }
.nav-tab.active { background: var(--accent); color: #fff; }

.nav-search-wrap { padding: 0 8px 8px; }
.input {
  width: 100%; background: var(--input); border: 1px solid var(--border); color: var(--fg);
  padding: 6px 10px; border-radius: 7px; font-size: 12.5px; outline: none; transition: border-color .15s ease;
}
.input:focus { border-color: var(--accent); }

.nav-tree { flex: 1; overflow-y: auto; padding: 0 6px 12px; }
.tree-group { margin-bottom: 4px; }
.tree-group-hdr {
  display: flex; align-items: center; gap: 6px; padding: 6px 8px; border-radius: 6px;
  cursor: pointer; font-weight: 600; font-size: 12.5px; color: var(--fg); transition: background .12s;
}
.tree-group-hdr:hover { background: var(--surface); }
.tree-group-hdr.done { color: var(--green); }
.tree-arrow { font-size: 10px; color: var(--muted); transition: transform .16s ease; width: 12px; text-align: center; flex-shrink: 0; }
.tree-group.open > .tree-group-hdr .tree-arrow { transform: rotate(90deg); }
.tree-group-body { display: none; padding-left: 12px; }
.tree-group.open > .tree-group-body { display: block; }
.tree-item {
  display: flex; align-items: center; gap: 6px; padding: 5px 8px; border-radius: 6px;
  cursor: pointer; font-size: 12px; color: #cfd6e6; transition: background .12s;
  white-space: nowrap; overflow: hidden; text-overflow: ellipsis;
}
.tree-item:hover { background: var(--surface); }
.tree-item.active { background: rgba(76,141,255,.22); color: #fff; font-weight: 600; }
.tree-item.done { color: var(--green); }
.tree-item.ai-edited { color: #7cc4ff; }
.tree-item.ai-edited.active { background: rgba(56, 139, 253, .30); color: #fff; }
.tree-group-hdr.ai-edited { color: #7cc4ff; }
.tree-pill { margin-left: auto; font-size: 10.5px; color: var(--muted); flex-shrink: 0; }
.tree-group-hdr.done .tree-pill { color: var(--green); }

/* Smooth Resizers (GPU composited, zero tearing!) */
.resizer-h {
  width: 5px; flex-shrink: 0; cursor: col-resize; background: transparent; position: relative; z-index: 5;
  transition: background .15s ease;
}
.resizer-h:hover, .resizer-h.active { background: var(--accent); }
.resizer-v {
  height: 5px; flex-shrink: 0; cursor: row-resize; background: var(--border); position: relative; z-index: 5;
  transition: background .15s ease;
}
.resizer-v:hover, .resizer-v.active { background: var(--accent); }

/* Right Main Pane */
.editor-main { flex: 1; min-width: 0; display: flex; flex-direction: column; overflow: hidden; }

/* Table area */
.table-pane { flex: 1; min-height: 120px; display: flex; flex-direction: column; overflow: hidden; background: var(--bg); }
.filter-bar {
  display: flex; align-items: center; gap: 8px; padding: 7px 10px;
  background: var(--panel); border-bottom: 1px solid var(--border); flex-wrap: wrap;
}
.chip-check {
  display: inline-flex; align-items: center; gap: 5px; padding: 4px 8px; border-radius: 6px;
  background: var(--surface); border: 1px solid var(--border); font-size: 11.5px; cursor: pointer;
  color: var(--muted); transition: all .14s;
}
.chip-check input { display: none; }
.chip-check.checked { background: rgba(76,141,255,.18); border-color: var(--accent); color: var(--fg); font-weight: 600; }
.scope-stats { margin-left: auto; font-size: 12px; color: var(--muted); white-space: nowrap; }
.scope-stats strong { color: var(--green); }

.table-scroll { flex: 1; overflow: auto; position: relative; }
table.entries-tbl { width: 100%; border-collapse: collapse; table-layout: fixed; font-size: 12.5px; }
table.entries-tbl thead { position: sticky; top: 0; z-index: 2; background: var(--surface); }
table.entries-tbl th {
  position: relative; user-select: none;
  text-align: left; padding: 7px 8px; font-weight: 600; color: var(--muted); font-size: 11.5px;
  border-bottom: 1px solid var(--border); border-right: 1px solid rgba(255,255,255,.05);
  white-space: nowrap; overflow: hidden; text-overflow: ellipsis;
}
table.entries-tbl th:last-child { border-right: none; }
.col-resizer {
  position: absolute; top: 0; right: -3px; width: 7px; height: 100%;
  cursor: col-resize; z-index: 4;
}
.col-resizer::after {
  content: ''; position: absolute; top: 4px; bottom: 4px; left: 3px; width: 2px;
  border-radius: 2px; background: transparent; transition: background .12s;
}
.col-resizer:hover::after, .col-resizer.active::after { background: var(--accent); }
table.entries-tbl td {
  padding: 5px 8px; border-bottom: 1px solid rgba(42,48,66,.55);
  white-space: nowrap; overflow: hidden; text-overflow: ellipsis; cursor: default;
}
table.entries-tbl tbody tr { transition: background .08s; }
table.entries-tbl tbody tr:hover { background: rgba(255,255,255,.035); }
table.entries-tbl tbody tr.selected { background: rgba(76,141,255,.24) !important; color: #fff; }
table.entries-tbl tbody tr.ai-edited { background: rgba(56, 139, 253, .14); }
table.entries-tbl tbody tr.ai-edited td.col-en,
table.entries-tbl tbody tr.ai-edited td.col-orig,
table.entries-tbl tbody tr.ai-edited td.col-edit { color: #7cc4ff; }
table.entries-tbl tbody tr.ai-edited td.col-stat { color: #38bdf8; font-weight: 700; }
table.entries-tbl tbody tr.reviewed td.col-en,
table.entries-tbl tbody tr.reviewed td.col-orig,
table.entries-tbl tbody tr.reviewed td.col-edit { color: #82e3b2; }
.btn-ai-active { background: rgba(56, 139, 253, .22) !important; border-color: #38bdf8 !important; color: #7cc4ff !important; }
table.entries-tbl tbody tr.modified td.col-edit { color: var(--green); font-weight: 500; }
table.entries-tbl tbody tr.ai-edited.modified td.col-edit { color: #7cc4ff; font-weight: 500; }
table.entries-tbl tbody tr.warning td.col-stat { color: var(--yellow); }
table.entries-tbl tbody tr.bookmark td.col-stat { color: var(--orange); }
.col-idx { width: 46px; text-align: right; color: var(--muted); font-family: var(--mono); font-size: 11.5px; }
.col-ctx { width: 150px; color: var(--muted); font-family: var(--mono); font-size: 11.5px; }
.col-spk { width: 118px; color: #c4b5fd; font-weight: 600; }
.speaker-pill {
  display: inline-flex; align-items: center; gap: 4px;
  padding: 2px 9px; border-radius: 99px; font-size: 12px; font-weight: 700;
  background: rgba(167, 139, 250, 0.16); border: 1px solid rgba(167, 139, 250, 0.42);
  color: #ddd6fe; flex-shrink: 0; white-space: nowrap;
}
.col-stat { width: 72px; text-align: center; font-weight: 700; }

/* Bottom Editor Pane */
.edit-pane {
  height: 360px; min-height: 230px; flex-shrink: 0; background: var(--panel);
  display: flex; flex-direction: column; overflow: hidden; padding: 8px 12px; gap: 6px;
}
.edit-hdr { display: flex; align-items: center; gap: 10px; }
.edit-ctx-title { font-weight: 700; color: var(--accent); font-size: 12.5px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.edit-metrics { margin-left: auto; font-size: 11.5px; color: var(--muted); white-space: nowrap; font-family: var(--mono); }

.ctx-strip { display: grid; grid-template-columns: 1fr 1fr; gap: 8px; }
.ctx-btn {
  background: var(--surface); border: 1px solid var(--border); border-radius: 6px; padding: 4px 8px;
  font-size: 11.5px; color: var(--muted); text-align: left; cursor: pointer;
  white-space: nowrap; overflow: hidden; text-overflow: ellipsis; transition: all .12s;
}
.ctx-btn:hover { background: var(--surface-2); color: var(--fg); border-color: #3d4660; }

.fmt-bar {
  display: flex; align-items: center; gap: 6px; background: var(--surface); padding: 4px 8px;
  border-radius: 7px; border: 1px solid var(--border); flex-wrap: wrap;
}
.fmt-bar .spacer { flex: 1; }
.select-sm {
  background: var(--input); border: 1px solid var(--border); color: var(--fg);
  padding: 3px 7px; border-radius: 6px; font-size: 11.5px; outline: none;
}

.edit-cols { flex: 1; min-height: 90px; display: grid; grid-template-columns: 1fr 1fr 1.15fr; gap: 8px; overflow: hidden; }
.ed-col { display: flex; flex-direction: column; min-height: 0; gap: 3px; }
.ed-col-hdr { display: flex; align-items: center; justify-content: space-between; font-size: 11.5px; font-weight: 700; }
.ed-textarea {
  flex: 1; min-height: 0; width: 100%; resize: none; background: var(--input);
  border: 1px solid var(--border); border-radius: 7px; padding: 8px 10px;
  font-family: var(--mono); font-size: var(--ed-fs); line-height: 1.45; outline: none;
  user-select: text; transition: border-color .15s;
}
.ed-textarea:focus { border-color: var(--accent); }
.ed-textarea.en { color: var(--en); }
.ed-textarea.orig { color: #9ea8bf; }
.ed-textarea.edit { color: var(--fg); }

.aux-grid { height: 112px; min-height: 76px; flex-shrink: 0; display: grid; grid-template-columns: 1.35fr 1fr; gap: 8px; overflow: hidden; }
.preview-box {
  background: #0a1020; border: 1px solid #26395c; border-radius: 7px; padding: 6px 8px;
  display: flex; flex-direction: column; overflow: hidden; gap: 4px;
}
.preview-hdr { display: flex; align-items: center; gap: 6px; font-size: 11.5px; font-weight: 700; }
.preview-hdr.ok { color: var(--green); }
.preview-hdr.err { color: var(--red); }
.num-sm {
  width: 46px; background: var(--input); border: 1px solid var(--border); color: var(--fg);
  padding: 2px 5px; border-radius: 5px; font-size: 11.5px; text-align: center;
}
.preview-body {
  flex: 1; overflow: auto; font-family: var(--mono); font-size: calc(var(--ed-fs) - 1px);
  line-height: 1.38; color: #f2f6ff; user-select: text; padding: 4px 2px;
}
.pv-frame {
  position: relative; box-sizing: content-box; display: inline-block; min-width: 100%;
}
.pv-box {
  position: relative; box-sizing: content-box;
  border-left: 2px solid rgba(99, 145, 255, 0.55);
  border-right: 2px dashed rgba(99, 145, 255, 0.8);
  border-bottom: 2px dashed rgba(99, 145, 255, 0.8);
  background: rgba(22, 34, 62, 0.35);
  padding: 2px 0;
}
.pv-box.over-x { border-right-color: rgba(255, 77, 94, 0.95); }
.pv-box.over-y { border-bottom-color: rgba(255, 77, 94, 0.95); }
.pv-box-cap {
  position: absolute; right: 4px; bottom: 2px;
  font-size: 10px; color: rgba(148, 176, 235, 0.72);
  pointer-events: none; user-select: none;
  background: rgba(10, 16, 32, 0.72); padding: 0 4px; border-radius: 3px;
}
.pv-box.over-y .pv-box-cap, .pv-box.over-x .pv-box-cap { color: rgba(255, 145, 158, 0.9); }
.pv-line {
  white-space: pre; min-height: 1.38em; padding-left: 4px;
}
.pv-below {
  box-sizing: content-box;
  border-left: 2px solid rgba(255, 77, 94, 0.75);
  border-right: 2px dashed rgba(255, 77, 94, 0.55);
  background: rgba(145, 32, 48, 0.36);
}
.pv-over-x { background: rgba(255, 77, 94, .45); color: #ffd2d7; border-radius: 2px; }
.pv-over-y { color: #ffb3bc; }

.gloss-box {
  background: var(--surface); border: 1px solid var(--border); border-radius: 7px; padding: 6px 8px;
  display: flex; flex-direction: column; gap: 5px; overflow: hidden;
}
.gloss-pills { flex: 1; overflow-y: auto; display: flex; flex-wrap: wrap; gap: 5px; align-content: flex-start; }
.gloss-pill {
  background: var(--panel); border: 1px solid var(--border); color: var(--en);
  padding: 3px 8px; border-radius: 99px; font-size: 11.5px; cursor: pointer; transition: all .12s;
}
.gloss-pill:hover { border-color: var(--accent); background: rgba(76,141,255,.15); color: #fff; }
.gl-gender-sel { min-width: 112px; }
.gl-gender-sel.g-m { color: #7cc4ff; border-color: rgba(56, 139, 253, .55); }
.gl-gender-sel.g-f { color: #f9a8d4; border-color: rgba(244, 114, 182, .55); }
.gl-gender-sel.g-n { color: var(--muted); }

.edit-foot { display: flex; align-items: center; gap: 6px; flex-shrink: 0; }
.warn-text { flex: 1; font-size: 11.5px; font-weight: 600; color: var(--yellow); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }

/* Bottom Status Bar */
.statusbar {
  height: 30px; flex-shrink: 0; background: var(--panel); border-top: 1px solid var(--border);
  display: flex; align-items: center; gap: 12px; padding: 0 12px; font-size: 12px;
}
.status-msg { flex: 1; color: var(--muted); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.overall-pill {
  display: flex; align-items: center; gap: 8px; background: var(--surface); border: 1px solid var(--border);
  padding: 2px 10px; border-radius: 99px; font-size: 11.5px; font-weight: 700; color: var(--green);
}
.progress-mini { width: 72px; height: 6px; background: var(--input); border-radius: 99px; overflow: hidden; }
.progress-mini-fill { height: 100%; background: var(--green); width: 0%; transition: width .35s ease; }
.overall-pill-ai { color: #7cc4ff; border-color: rgba(56, 139, 253, .38); }
.progress-mini-fill-ai { background: #38bdf8; }

/* Secondary Workspaces (Search, Glossary, Tools) */
.page-wrap { flex: 1; overflow-y: auto; padding: 18px 22px; display: flex; flex-direction: column; gap: 16px; max-width: 1400px; margin: 0 auto; width: 100%; }
.card { background: var(--panel); border: 1px solid var(--border); border-radius: 10px; padding: 16px; display: flex; flex-direction: column; gap: 12px; }
.card-title { font-size: 14.5px; font-weight: 700; display: flex; align-items: center; gap: 8px; }
.card-sub { font-size: 12px; color: var(--muted); }
.grid-2 { display: grid; grid-template-columns: repeat(auto-fit, minmax(380px, 1fr)); gap: 14px; }
.row-flex { display: flex; align-items: center; gap: 8px; flex-wrap: wrap; }

/* Context menu */
.ctx-menu {
  position: fixed; z-index: 9999; background: var(--panel); border: 1px solid #3a435c;
  border-radius: 8px; padding: 5px; min-width: 240px; box-shadow: 0 12px 32px rgba(0,0,0,.55);
  display: none; animation: popIn .11s ease;
}
@keyframes popIn { from { opacity: 0; transform: scale(.97); } to { opacity: 1; transform: scale(1); } }
.ctx-menu-item {
  padding: 7px 10px; border-radius: 6px; font-size: 12.5px; cursor: pointer;
  display: flex; align-items: center; gap: 8px; transition: background .1s;
}
.ctx-menu-item:hover { background: var(--accent); color: #fff; }
.ctx-menu-sep { height: 1px; background: var(--border); margin: 4px 2px; }

/* Word Modal */
.modal-backdrop {
  position: fixed; inset: 0; background: rgba(5,7,12,.72); backdrop-filter: blur(4px);
  z-index: 5000; display: none; align-items: center; justify-content: center; padding: 20px;
}
.modal-backdrop.open { display: flex; animation: fadeIn .15s ease; }
.modal {
  width: min(1240px, 95vw); height: min(820px, 90vh); background: var(--panel);
  border: 1px solid #39435e; border-radius: 12px; display: flex; flex-direction: column; overflow: hidden;
  box-shadow: 0 20px 60px rgba(0,0,0,.6);
}
.modal-hdr { padding: 10px 14px; background: var(--surface); border-bottom: 1px solid var(--border); display: flex; align-items: center; gap: 8px; flex-wrap: wrap; }
.modal-body { flex: 1; display: grid; grid-template-columns: 1fr 1fr; gap: 10px; padding: 12px; overflow: hidden; }

/* Toast */
.toast-wrap { position: fixed; bottom: 42px; right: 16px; z-index: 9000; display: flex; flex-direction: column; gap: 6px; pointer-events: none; }
.toast {
  background: var(--surface-2); border: 1px solid #3f4a66; color: var(--fg); padding: 9px 14px;
  border-radius: 8px; font-size: 12.5px; font-weight: 500; box-shadow: 0 8px 24px rgba(0,0,0,.45);
  animation: toastIn .2s cubic-bezier(.22,1,.36,1);
}
.toast.ok { border-left: 3px solid var(--green); }
.toast.err { border-left: 3px solid var(--red); }
@keyframes toastIn { from { opacity: 0; transform: translateY(8px); } to { opacity: 1; transform: translateY(0); } }
</style>
</head>
<body>
<div class="app">
  <!-- Top Header -->
  <header class="topbar">
    <div class="brand"><span class="brand-dot"></span>Daybreak 2 RU</div>
    <nav class="ws-tabs">
      <button class="ws-tab active" data-ws="editor">✏ Редактор</button>
      <button class="ws-tab" data-ws="search">🔎 Поиск и замена</button>
      <button class="ws-tab" data-ws="glossary">📖 Глоссарий</button>
      <button class="ws-tab" data-ws="tools">⚙ Инструменты</button>
    </nav>
    <div class="top-spacer"></div>
    <div class="top-actions">
      <span id="enBadge" class="badge">EN: не подключён</span>
      <button id="btnSaveAll" class="btn btn-primary" title="Ctrl+S">💾 Сохранить <span id="modBadge" class="badge" style="background:rgba(255,255,255,.2);color:#fff;">0</span></button>
      <button id="btnSteam" class="btn btn-green">▶ Играть</button>
    </div>
  </header>

  <!-- WORKSPACE 1: EDITOR -->
  <main id="ws-editor" class="workspace active">
    <aside id="sidebar" class="sidebar">
      <div class="nav-tabs">
        <button class="nav-tab active" data-nav="story">📖 Сюжет</button>
        <button class="nav-tab" data-nav="npc">💬 NPC</button>
        <button class="nav-tab" data-nav="books">📰 Книги</button>
        <button class="nav-tab" data-nav="files">📁 Файлы</button>
      </div>
      <div class="nav-search-wrap">
        <input id="navSearch" class="input" placeholder="Фильтр сцен, NPC, книг, файлов...">
      </div>
      <div id="navTree" class="nav-tree"></div>
    </aside>

    <div id="hResizer" class="resizer-h" title="Потяните, чтобы изменить ширину панели"></div>

    <section class="editor-main">
      <!-- Top: Entries Table -->
      <div class="table-pane">
        <div class="filter-bar">
          <button id="btnToggleSidebar" class="btn btn-sm" title="Скрыть/показать левую панель">◧</button>
          <input id="strFilter" class="input" style="width:180px;padding:4px 8px;" placeholder="Фильтр строк (Ctrl+F)">
          <label class="chip-check checked"><input type="checkbox" id="fCyr" checked>Кириллица</label>
          <label class="chip-check"><input type="checkbox" id="fMod">Изменённые</label>
          <label class="chip-check"><input type="checkbox" id="fWarn">⚠ Теги/Глосс.</label>
          <label class="chip-check"><input type="checkbox" id="fLat">EN</label>
          <label class="chip-check"><input type="checkbox" id="fBm">★</label>
          <label class="chip-check" title="Отредактировано ИИ"><input type="checkbox" id="fAi">🤖 ИИ</label>
          <div id="scopeStats" class="scope-stats">Выберите сцену, NPC или файл слева</div>
        </div>
        <div id="tableScroll" class="table-scroll">
          <table id="mainEntriesTbl" class="entries-tbl">
            <thead>
              <tr>
                <th class="col-idx">#</th>
                <th class="col-ctx">Контекст</th>
                <th class="col-spk">Персонаж</th>
                <th>Английский (EN)</th>
                <th>Исходный (RU)</th>
                <th>Редактура (RU)</th>
                <th class="col-stat">Статус</th>
              </tr>
            </thead>
            <tbody id="entriesBody"></tbody>
          </table>
        </div>
      </div>

      <div id="vResizer" class="resizer-v" title="Потяните, чтобы изменить высоту редактора"></div>

      <!-- Bottom: 3-Column Editor + Preview -->
      <div id="editPane" class="edit-pane">
        <div class="edit-hdr">
          <span id="edSpeaker" class="speaker-pill" style="display:none;"></span>
          <div id="edCtxTitle" class="edit-ctx-title">Выберите строку для редактирования</div>
          <div id="edMetrics" class="edit-metrics"></div>
        </div>
        <div class="ctx-strip">
          <button id="btnPrevCtx" class="ctx-btn">▲ Пред.: —</button>
          <button id="btnNextCtx" class="ctx-btn">▼ След.: —</button>
        </div>
        <div class="fmt-bar">
          <button class="btn btn-sm" data-fmt="neat" title="Авто-вёрстка по ширине с учётом масштаба шрифта, абзацев, красной строки и правил типографики">📝 По правилам</button>
          <button class="btn btn-sm" data-fmt="justify">☰ По ширине</button>
          <button class="btn btn-sm" data-fmt="fit">📐 Подогнать</button>
          <button class="btn btn-sm" data-fmt="unwrap">🔗 Склеить</button>
          <select id="fmtMore" class="select-sm">
            <option value="">¶ Ещё формат...</option>
            <option value="left">⫷ По левому</option>
            <option value="center">≡ По центру</option>
            <option value="right">⫸ По правому</option>
            <option value="indent_plus">→| Отступ +</option>
            <option value="indent_minus">|← Отступ −</option>
            <option value="first_indent">¶→ Красная строка</option>
          </select>
          <span class="spacer"></span>
          <button id="btnFontMinus" class="btn btn-sm">A−</button>
          <span id="fontSizeLbl" style="font-size:11.5px;color:var(--muted);min-width:30px;text-align:center;">14px</span>
          <button id="btnFontPlus" class="btn btn-sm">A+</button>
          <button id="btnWordModal" class="btn btn-sm btn-primary">⛶ Word-редактор</button>
        </div>

        <div class="edit-cols">
          <div class="ed-col">
            <div class="ed-col-hdr" style="color:var(--en);"><span>🇬🇧 Английский (EN)</span><button class="btn btn-sm btn-ghost" id="btnCopyEn">📋</button></div>
            <textarea id="txtEn" class="ed-textarea en" readonly></textarea>
          </div>
          <div class="ed-col">
            <div class="ed-col-hdr" style="color:var(--muted);"><span>🤖 Исходный (RU)</span><button class="btn btn-sm btn-ghost" id="btnCopyOrig">📋</button></div>
            <textarea id="txtOrig" class="ed-textarea orig" readonly></textarea>
          </div>
          <div class="ed-col">
            <div class="ed-col-hdr" style="color:var(--green);"><span>✏ Ваш перевод (Ctrl+Enter — далее)</span><button class="btn btn-sm btn-ghost" id="btnCopyEdit">📋</button></div>
            <textarea id="txtEdit" class="ed-textarea edit"></textarea>
          </div>
        </div>

        <div class="aux-grid">
          <div class="preview-box">
            <div class="preview-hdr ok" id="pvHdr">
              <span id="pvHdrText">Предпросмотр в игре:</span>
              <span style="flex:1"></span>
              <select id="pvPreset" class="select-sm"></select>
              <input id="pvW" class="num-sm" type="number" min="20" max="120" value="50">
              <span style="color:var(--muted);">×</span>
              <input id="pvL" class="num-sm" type="number" min="1" max="40" value="3">
            </div>
            <div id="pvBody" class="preview-body"></div>
          </div>
          <div class="gloss-box">
            <div style="font-size:11px;color:var(--muted);font-weight:600;">Глоссарий для текущей строки (клик — вставить):</div>
            <div id="glossPills" class="gloss-pills"><span style="color:var(--muted);font-size:11.5px;">Совпадений нет</span></div>
          </div>
        </div>

        <div class="edit-foot">
          <div id="warnText" class="warn-text"></div>
          <button class="btn btn-sm" id="btnInsDash">—</button>
          <button class="btn btn-sm" id="btnInsQuotes">""</button>
          <button class="btn btn-sm" id="btnReset">Сброс</button>
          <button class="btn btn-sm" id="btnTypo" title="Ctrl+T">✨ Типограф</button>
          <button class="btn btn-sm" id="btnBookmark" title="Ctrl+B">★ Закладка</button>
          <button class="btn btn-sm" id="btnAiEdited" title="Отметка ИИ (Ctrl+I)">🤖 ИИ</button>
          <button class="btn btn-sm" id="btnReviewed" title="Ctrl+D">✓ Проверено</button>
          <button class="btn btn-sm btn-primary" id="btnNext" title="Ctrl+Enter">Далее ↵</button>
        </div>
      </div>
    </section>
  </main>

  <!-- WORKSPACE 2: SEARCH & REPLACE -->
  <main id="ws-search" class="workspace">
    <div class="page-wrap">
      <div class="card">
        <div class="card-title">🔎 Глобальный поиск и замена по всему русификатору</div>
        <div class="row-flex">
          <input id="gsFind" class="input" style="flex:1;min-width:220px;" placeholder="Что искать...">
          <input id="gsRepl" class="input" style="flex:1;min-width:220px;" placeholder="Заменить на (опционально)...">
          <label class="chip-check"><input type="checkbox" id="gsCase">Регистр</label>
          <label class="chip-check"><input type="checkbox" id="gsRegex">Regex</label>
          <label class="chip-check"><input type="checkbox" id="gsWhole">Целое слово</label>
          <label class="chip-check"><input type="checkbox" id="gsEn">В EN</label>
          <button id="btnGsFind" class="btn btn-primary">Найти везде</button>
          <button id="btnGsApply" class="btn">Заменить во всех</button>
        </div>
        <div id="gsStatus" class="card-sub">Введите запрос и нажмите «Найти везде». Клик по результату откроет строку в редакторе.</div>
        <div style="max-height:300px;overflow:auto;border:1px solid var(--border);border-radius:7px;">
          <table class="entries-tbl">
            <thead><tr><th style="width:220px;">Файл</th><th style="width:170px;">Контекст</th><th>Текст</th></tr></thead>
            <tbody id="gsBody"></tbody>
          </table>
        </div>
      </div>

      <div class="card">
        <div class="card-title">🔤 Массовая замена символов во всех файлах (защита игровых тегов)</div>
        <div class="card-sub">Удобно убирать символы, которых нет в шрифте игры (`« » „ — –`), по всем 551 файлам сразу.</div>
        <div class="row-flex">
          <input id="symPairs" class="input" style="flex:1;" value="«=&quot;; »=&quot;; „=&quot;; —=-; –=-" placeholder="Пары через точку с запятой: «=&quot;; »=&quot;; —=-">
          <button id="btnSymPreview" class="btn">Предпросмотр</button>
          <button id="btnSymApply" class="btn btn-primary">Применить ко всем файлам</button>
        </div>
        <div id="symStatus" class="card-sub"></div>
      </div>
    </div>
  </main>

  <!-- WORKSPACE 3: GLOSSARY -->
  <main id="ws-glossary" class="workspace">
    <div class="page-wrap">
      <div class="card">
        <div class="row-flex" style="justify-content:space-between;">
          <div>
            <div class="card-title">📖 Глоссарий имён и терминов</div>
            <div class="card-sub">Подсказывает правильные переводы в редакторе и находит несовпадения по всему русификатору.</div>
          </div>
          <div class="row-flex">
            <button id="btnGlossAutofill" class="btn">✨ Заполнить из t_name.tbl</button>
            <button id="btnGlossAudit" class="btn btn-primary">🔍 Аудит всего проекта</button>
          </div>
        </div>
        <div class="row-flex">
          <input id="glEn" class="input" style="flex:1;" placeholder="EN термин (напр. Van Arkride)">
          <input id="glRu" class="input" style="flex:1;" placeholder="Правильный RU (напр. Ван Аркрайд)">
          <input id="glWrong" class="input" style="flex:1;" placeholder="Ошибочные варианты через запятую">
          <select id="glGender" class="select-sm gl-gender-sel" title="Пол персонажа">
            <option value="">Пол: —</option>
            <option value="m">♂ Мужской</option>
            <option value="f">♀ Женский</option>
            <option value="n">⚪ Нейтр.</option>
          </select>
          <button id="btnGlossAdd" class="btn btn-primary">+ Добавить</button>
        </div>
        <div style="max-height:320px;overflow:auto;border:1px solid var(--border);border-radius:7px;">
          <table class="entries-tbl">
            <thead><tr><th style="width:200px;">EN</th><th style="width:200px;">Правильный RU</th><th style="width:128px;">Пол</th><th>Ошибочные варианты</th><th style="width:52px;"></th></tr></thead>
            <tbody id="glossBody"></tbody>
          </table>
        </div>
      </div>
      <div class="card" id="glossAuditCard" style="display:none;">
        <div class="card-title">⚠ Найденные расхождения с глоссарием (<span id="glossAuditCnt">0</span>)</div>
        <div style="max-height:260px;overflow:auto;border:1px solid var(--border);border-radius:7px;">
          <table class="entries-tbl">
            <thead><tr><th style="width:220px;">Файл</th><th style="width:160px;">Контекст</th><th>Проблема</th></tr></thead>
            <tbody id="glossAuditBody"></tbody>
          </table>
        </div>
      </div>
    </div>
  </main>

  <!-- WORKSPACE 4: TOOLS & EXPORT -->
  <main id="ws-tools" class="workspace">
    <div class="page-wrap">
      <div class="grid-2">
        <div class="card">
          <div class="card-title">📂 Файлы русификатора и Steam (EN)</div>
          <div id="modPathInfo" class="card-sub">Папка мода не выбрана</div>
          <div class="row-flex">
            <button id="btnOpenModFolder" class="btn btn-primary">📂 Открыть папку мода</button>
            <button id="btnOpenModFile" class="btn">📄 Открыть RU_MOD.p3a / YAML</button>
          </div>
          <div class="row-flex">
            <button id="btnConnectEnFolder" class="btn">🇬🇧 Подключить папку игры (Steam)</button>
            <button id="btnConnectEnFile" class="btn">🇬🇧 Выбрать .p3a / YAML</button>
          </div>
        </div>

        <div class="card">
          <div class="card-title">📦 Экспорт готового русификатора</div>
          <div class="card-sub">Копирует обновлённые RU_MOD.p3a, multilanguage/*.yaml и Readme_rus.rtf в отдельную папку без .bak файлов.</div>
          <div class="row-flex">
            <button id="btnExportMod" class="btn btn-green">📦 Скопировать мод в папку...</button>
          </div>
        </div>

        <div class="card">
          <div class="card-title">🔡 Шрифт игры и вёрстка книг</div>
          <div id="fontInfo" class="card-sub">Масштаб шрифта игры: 100% • Книги и газеты: &lt;s20&gt;</div>
          <div class="row-flex">
            <span style="font-size:12px;color:var(--muted);">Шрифт .fnt:</span>
            <input id="gameFontScale" class="num-sm" style="width:68px;" type="number" min="70" max="130" value="100">
            <span style="color:var(--muted);">%</span>
            <button id="btnApplyGameFont" class="btn">Сохранить .fnt</button>
          </div>
          <div class="row-flex">
            <span style="font-size:12px;color:var(--muted);">Книги и газеты &lt;sNN&gt;:</span>
            <input id="bookFontPx" class="num-sm" style="width:68px;" type="number" min="0" max="40" value="20" title="0 = отключить авто-размер для книг">
            <span style="color:var(--muted);font-size:11.5px;">px (0 = выкл.)</span>
            <button id="btnSaveBookFont" class="btn">Сохранить</button>
            <button id="btnApplyBookFontAll" class="btn btn-primary">Применить ко всем книгам</button>
            <button id="btnReflowBooks" class="btn">📰 Переверстать книги</button>
          </div>
        </div>

        <div class="card">
          <div class="card-title">📤 Экспорт / Импорт и Сессии</div>
          <div class="card-sub">Обмен с Excel (CSV), JSON или сохранение резервной сессии .d2proj.json.</div>
          <div class="row-flex">
            <button class="btn" data-io="export_csv">📤 CSV (файл)</button>
            <button class="btn" data-io="export_csv_all">📤 CSV (весь мод)</button>
            <button class="btn" data-io="import_csv">📥 Импорт CSV</button>
            <button class="btn" data-io="save_session">💾 Сессия</button>
            <button class="btn" data-io="load_session">📂 Сессия</button>
          </div>
        </div>
      </div>

      <div class="card">
        <div class="card-title">⌨ Горячие клавиши (работают на любой раскладке Windows: RU / EN)</div>
        <div class="card-sub" style="line-height:1.7;">
          <b>Ctrl+S</b> — сохранить в RU_MOD.p3a / YAML &nbsp;•&nbsp;
          <b>Ctrl+D</b> — отметить строку (или все выделенные) как «✓ Проверено» &nbsp;•&nbsp;
          <b>Ctrl+B</b> — «★ Закладка» &nbsp;•&nbsp;
          <b>Ctrl+T</b> — умный типограф &nbsp;•&nbsp;
          <b>Ctrl+Enter</b> — применить и перейти к следующей &nbsp;•&nbsp;
          <b>Ctrl+F</b> — фильтр строк &nbsp;•&nbsp;
          <b>Alt+↑ / Alt+↓</b> — пред./след. строка &nbsp;•&nbsp;
          <b>ЛКМ + протяжка</b> — выделить сразу несколько строк в таблице &nbsp;•&nbsp;
          <b>ПКМ по главе/сцене слева</b> — отметить всю главу или сцену проверенной
        </div>
      </div>
    </div>
  </main>

  <!-- Bottom Status Bar -->
  <footer class="statusbar">
    <div id="statusMsg" class="status-msg">Загрузка редактора...</div>
    <div class="overall-pill overall-pill-ai" id="overallAiPill" title="Строки, отмеченные синей галочкой «🤖 ИИ» (ещё не проверенные вручную)">
      <div class="progress-mini"><div id="overallAiBar" class="progress-mini-fill progress-mini-fill-ai"></div></div>
      <span id="overallAiText">🤖 ИИ: —</span>
    </div>
    <div class="overall-pill" id="overallPill">
      <div class="progress-mini"><div id="overallBar" class="progress-mini-fill"></div></div>
      <span id="overallText">Общая вычитка: —</span>
    </div>
  </footer>
</div>

<!-- Word Expanded Modal -->
<div id="wordModal" class="modal-backdrop">
  <div class="modal">
    <div class="modal-hdr">
      <strong id="wmTitle">⛶ Большой редактор (Word)</strong>
      <span style="flex:1"></span>
      <button class="btn btn-sm" id="wmPrev">◀ Пред.</button>
      <button class="btn btn-sm" id="wmNext">След. ▶</button>
      <button class="btn btn-sm" data-wmfmt="neat" title="Авто-вёрстка по ширине с учётом масштаба шрифта, абзацев, красной строки и правил типографики">📝 По правилам</button>
      <button class="btn btn-sm" data-wmfmt="justify">☰ По ширине</button>
      <button class="btn btn-sm" data-wmfmt="fit">📐 Подогнать</button>
      <button class="btn btn-sm" data-wmfmt="typo">✨ Типограф</button>
      <button class="btn btn-sm btn-primary" id="wmSaveClose">✓ Применить и закрыть</button>
    </div>
    <div class="modal-body">
      <textarea id="wmText" class="ed-textarea edit" style="height:100%;"></textarea>
      <div class="preview-box" style="height:100%;">
        <div class="preview-hdr ok" id="wmPvHdr">Предпросмотр в игре</div>
        <div id="wmPvBody" class="preview-body"></div>
      </div>
    </div>
  </div>
</div>

<!-- Context Menu -->
<div id="ctxMenu" class="ctx-menu"></div>
<div id="toasts" class="toast-wrap"></div>

<script>
const S = {
  navTab: 'story',
  navData: { story: [], npc: [], books: [], files: [] },
  openGroups: new Set(),
  currentVpath: null,
  currentFunc: null,
  currentEntryIds: null,
  currentTitle: '',
  entries: [],
  selectedIds: new Set(),
  anchorIdx: -1,
  draggingRows: false,
  currentEntryId: null,
  presets: {},
  edFs: 14,
};

const $ = id => document.getElementById(id);
async function api(url, body = null) {
  const opt = body === null ? { method: 'GET' } : { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(body) };
  const r = await fetch(url, opt);
  const data = await r.json();
  if (!r.ok || data.error) throw new Error(data.error || ('HTTP ' + r.status));
  return data;
}
function toast(msg, kind = 'ok') {
  const el = document.createElement('div');
  el.className = 'toast ' + kind;
  el.textContent = msg;
  $('toasts').appendChild(el);
  setTimeout(() => { el.style.opacity = '0'; el.style.transition = 'opacity .25s'; setTimeout(() => el.remove(), 260); }, 2800);
}
function setStatus(msg) { $('statusMsg').textContent = msg; }
function esc(s) { return String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c])); }

/* Workspace tabs */
document.querySelectorAll('.ws-tab').forEach(btn => {
  btn.addEventListener('click', () => {
    document.querySelectorAll('.ws-tab').forEach(b => b.classList.remove('active'));
    document.querySelectorAll('.workspace').forEach(w => w.classList.remove('active'));
    btn.classList.add('active');
    $('ws-' + btn.dataset.ws).classList.add('active');
    if (btn.dataset.ws === 'glossary') loadGlossary();
  });
});

/* Chip checkboxes */
document.querySelectorAll('.chip-check input').forEach(cb => {
  const sync = () => cb.parentElement.classList.toggle('checked', cb.checked);
  cb.addEventListener('change', () => { sync(); if (['fCyr','fMod','fWarn','fLat','fBm','fAi'].includes(cb.id)) loadEntries(true); });
  sync();
});

/* Smooth GPU Resizers */
(() => {
  const sb = $('sidebar'), hr = $('hResizer');
  let dragH = false;
  hr.addEventListener('mousedown', e => { dragH = true; hr.classList.add('active'); sb.classList.add('dragging'); e.preventDefault(); });
  window.addEventListener('mousemove', e => {
    if (!dragH) return;
    const w = Math.max(220, Math.min(560, e.clientX));
    sb.style.width = w + 'px';
  });
  window.addEventListener('mouseup', () => {
    if (dragH) { dragH = false; hr.classList.remove('active'); sb.classList.remove('dragging'); localStorage.setItem('d2_sb_w', sb.style.width); }
  });
  const savedW = localStorage.getItem('d2_sb_w');
  if (savedW) sb.style.width = savedW;

  const ep = $('editPane'), vr = $('vResizer');
  let dragV = false;
  vr.addEventListener('mousedown', e => { dragV = true; vr.classList.add('active'); e.preventDefault(); });
  window.addEventListener('mousemove', e => {
    if (!dragV) return;
    const h = Math.max(230, Math.min(window.innerHeight - 200, window.innerHeight - e.clientY - 30));
    ep.style.height = h + 'px';
  });
  window.addEventListener('mouseup', () => {
    if (dragV) { dragV = false; vr.classList.remove('active'); localStorage.setItem('d2_ed_h', ep.style.height); }
  });
  const savedH = localStorage.getItem('d2_ed_h');
  if (savedH) ep.style.height = savedH;
})();

$('btnToggleSidebar').addEventListener('click', () => {
  $('sidebar').classList.toggle('collapsed');
  $('btnToggleSidebar').classList.toggle('btn-primary', $('sidebar').classList.contains('collapsed'));
});

/* State & Polling */
let stateTimer = null;
async function refreshState() {
  try {
    const st = await api('/api/state');
    $('modBadge').textContent = st.modified_count;
    $('modPathInfo').textContent = st.mod_path ? ('Открыто: ' + st.mod_path) : 'Папка мода не выбрана';
    if (st.en.loaded) {
      $('enBadge').textContent = `EN: ${st.en.n_p3a} P3A / ${st.en.n_yaml} YAML`;
      $('enBadge').className = 'badge badge-green';
    } else if (st.en.needs_zstd) {
      $('enBadge').textContent = 'EN: нужен zstandard';
      $('enBadge').className = 'badge';
    } else {
      $('enBadge').textContent = 'EN: не подключён';
      $('enBadge').className = 'badge';
    }
    if (!st.loaded) {
      $('overallText').textContent = 'Общая вычитка: —';
      $('overallBar').style.width = '0%';
      $('overallAiText').textContent = '🤖 ИИ: —';
      $('overallAiBar').style.width = '0%';
    } else if (!st.totals_ready) {
      $('overallText').textContent = `Общая вычитка: подсчёт... (✓ ${st.overall.rev_all})`;
      $('overallAiText').textContent = `🤖 ИИ: подсчёт... (${st.overall.ai_all || 0})`;
    } else {
      const o = st.overall;
      $('overallText').textContent = `Общая вычитка: ${o.pct_all} (кир: ${o.pct_cyr}) • ${o.rev_cyr}/${o.tot_cyr} кир.`;
      const p = o.tot_cyr > 0 ? Math.min(100, (o.rev_cyr * 100 / o.tot_cyr)) : 0;
      $('overallBar').style.width = p.toFixed(2) + '%';
      $('overallAiText').textContent = `🤖 ИИ: ${o.ai_pct_all} (кир: ${o.ai_pct_cyr}) • ${o.ai_cyr}/${o.tot_cyr} кир.`;
      const pAi = o.tot_cyr > 0 ? Math.min(100, (o.ai_cyr * 100 / o.tot_cyr)) : 0;
      $('overallAiBar').style.width = pAi.toFixed(2) + '%';
    }
    if (st.game_font) {
      const bpx = st.game_font.book_font_size_px ?? 20;
      const btxt = bpx > 0 ? `<s${bpx}>` : 'выкл.';
      $('fontInfo').textContent = `Масштаб шрифта игры: ${st.game_font.scale_pct}%${st.game_font.modified ? ' (изменён)' : ''} • Книги и газеты: ${btxt}`;
      $('gameFontScale').value = st.game_font.scale_pct;
      if ($('bookFontPx')) $('bookFontPx').value = bpx;
    }
    if (st.presets && !Object.keys(S.presets).length) {
      S.presets = st.presets;
      $('pvPreset').innerHTML = Object.keys(st.presets).map(k => `<option value="${esc(k)}">${esc(k)}</option>`).join('');
    }
    if (st.loaded && (!st.chronology_ready || !st.totals_ready)) {
      if (!stateTimer) stateTimer = setTimeout(async () => { stateTimer = null; await refreshState(); await loadNav(S.navTab); }, 900);
    }
  } catch (e) { console.error(e); }
}

/* Navigation Trees */
document.querySelectorAll('.nav-tab').forEach(btn => {
  btn.addEventListener('click', () => {
    document.querySelectorAll('.nav-tab').forEach(b => b.classList.remove('active'));
    btn.classList.add('active');
    S.navTab = btn.dataset.nav;
    loadNav(S.navTab);
  });
});
$('navSearch').addEventListener('input', () => renderNavTree());

async function loadNav(tab = S.navTab) {
  try {
    const res = await api('/api/nav?tab=' + encodeURIComponent(tab));
    S.navData[tab] = res.groups || [];
    renderNavTree();
  } catch (e) { console.error(e); }
}

function renderNavTree() {
  const q = $('navSearch').value.trim().toLowerCase();
  const groups = S.navData[S.navTab] || [];
  const box = $('navTree');
  if (!groups.length) {
    box.innerHTML = '<div style="padding:14px;color:var(--muted);font-size:12px;">Загрузка или нет элементов...</div>';
    return;
  }
  const frag = document.createDocumentFragment();
  for (const g of groups) {
    const items = q ? g.items.filter(it => (g.title + ' ' + it.label).toLowerCase().includes(q)) : g.items;
    if (q && !items.length) continue;
    const gKey = S.navTab + ':' + g.id;
    const isOpen = Boolean(q) || S.openGroups.has(gKey);
    const grp = document.createElement('div');
    grp.className = 'tree-group' + (isOpen ? ' open' : '');

    const hdr = document.createElement('div');
    hdr.className = 'tree-group-hdr' + (g.done ? ' done' : (g.has_ai ? ' ai-edited' : ''));
    const aiPart = (!g.done && g.ai_cnt > 0) ? ` • 🤖 ${g.ai_cnt}` : '';
    const pill = g.done ? `✓ ${g.done_cnt}/${g.total_cnt}` : ((g.done_cnt > 0 ? `${g.done_cnt}/${g.total_cnt} ✓` : `${g.total_cnt}`) + aiPart);
    const hdrPrefix = g.done ? '✓ ' : (g.has_ai ? '🤖 ' : '');
    hdr.innerHTML = `<span class="tree-arrow">▶</span><span style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap;">${hdrPrefix}${esc(g.title)}</span><span class="tree-pill">(${pill})</span>`;
    hdr.addEventListener('click', () => {
      grp.classList.toggle('open');
      if (grp.classList.contains('open')) S.openGroups.add(gKey); else S.openGroups.delete(gKey);
    });
    hdr.addEventListener('contextmenu', e => {
      e.preventDefault();
      const scopes = g.items.map(it => ({ vpath: it.vpath, func_name: it.func_name || null, entry_ids: it.entry_ids || null }));
      showCtxMenu(e.clientX, e.clientY, [
        { label: `✓ Отметить всё в «${g.title}» проверенным (кириллица)`, fn: () => markScopes(scopes, true, true) },
        { label: `✓ Отметить вообще все строки в «${g.title}»`, fn: () => markScopes(scopes, true, false) },
        { sep: true },
        { label: `✗ Снять проверку со всего раздела`, fn: () => markScopes(scopes, false, false) },
      ]);
    });
    grp.appendChild(hdr);

    const body = document.createElement('div');
    body.className = 'tree-group-body';
    for (const it of items) {
      const row = document.createElement('div');
      const isAct = (S.currentVpath === it.vpath && (S.currentFunc || null) === (it.func_name || null) && JSON.stringify(S.currentEntryIds || null) === JSON.stringify(it.entry_ids || null));
      row.className = 'tree-item' + (it.done ? ' done' : (it.ai ? ' ai-edited' : '')) + (isAct ? ' active' : '');
      row.title = it.label;
      row.textContent = (it.done ? '✓ ' : (it.ai ? '🤖 ' : '')) + it.label;
      row.addEventListener('click', () => openNavItem(it));
      row.addEventListener('contextmenu', e => {
        e.preventDefault();
        const sc = [{ vpath: it.vpath, func_name: it.func_name || null, entry_ids: it.entry_ids || null }];
        showCtxMenu(e.clientX, e.clientY, [
          { label: '✓ Отметить полностью проверенным (кириллица)', fn: () => markScopes(sc, true, true) },
          { label: '✓ Отметить вообще все строки проверенными', fn: () => markScopes(sc, true, false) },
          { sep: true },
          { label: '✗ Снять проверку', fn: () => markScopes(sc, false, false) },
        ]);
      });
      body.appendChild(row);
    }
    grp.appendChild(body);
    frag.appendChild(grp);
  }
  box.innerHTML = '';
  box.appendChild(frag);
}

async function openNavItem(it, jumpEntryId = null) {
  S.currentVpath = it.vpath;
  S.currentFunc = it.func_name || null;
  S.currentEntryIds = it.entry_ids || null;
  S.currentTitle = it.title || it.label;
  renderNavTree();
  await loadEntries(false, jumpEntryId || it.target_eid || null);
  setStatus('Открыто: ' + S.currentTitle);
}

let filterTimer = null;
$('strFilter').addEventListener('input', () => { clearTimeout(filterTimer); filterTimer = setTimeout(() => loadEntries(true), 140); });

async function loadEntries(keepSelection = false, jumpEntryId = null) {
  if (!S.currentVpath) return;
  try {
    const res = await api('/api/entries', {
      vpath: S.currentVpath,
      func_filter: S.currentFunc,
      entry_ids: S.currentEntryIds,
      only_cyr: $('fCyr').checked,
      only_mod: $('fMod').checked,
      only_warn: $('fWarn').checked,
      only_latin: $('fLat').checked,
      only_bm: $('fBm').checked,
      only_ai: $('fAi').checked,
      query: $('strFilter').value.trim(),
    });
    S.entries = res.entries || [];
    if (res.preset_default && S.presets[res.preset_default]) {
      $('pvPreset').value = res.preset_default;
      const [pw, pl] = S.presets[res.preset_default];
      $('pvW').value = pw; $('pvL').value = pl;
    }
    $('scopeStats').innerHTML = `Показано: ${res.shown}/${res.total} | Вычитано: <strong>${res.pct_all}</strong> (кир: <strong>${res.pct_cyr}</strong>)`;
    renderEntriesTable();

    if (jumpEntryId && S.entries.some(e => e.entry_id === jumpEntryId)) {
      selectSingleEntry(jumpEntryId, true);
    } else if (keepSelection && S.currentEntryId && S.entries.some(e => e.entry_id === S.currentEntryId)) {
      selectSingleEntry(S.currentEntryId, false);
    } else if (S.entries.length) {
      selectSingleEntry(S.entries[0].entry_id, true);
    } else {
      S.currentEntryId = null;
      $('txtEn').value = ''; $('txtOrig').value = ''; $('txtEdit').value = '';
      $('pvBody').innerHTML = '';
    }
  } catch (e) { toast(e.message, 'err'); }
}

function renderEntriesTable() {
  const tb = $('entriesBody');
  const frag = document.createDocumentFragment();
  S.entries.forEach((e, i) => {
    const tr = document.createElement('tr');
    tr.dataset.eid = e.entry_id;
    tr.dataset.idx = i;
    tr.className = rowClass(e);
    const stat = rowStat(e);
    tr.innerHTML = `<td class="col-idx">${e.idx}</td><td class="col-ctx" title="${esc(e.context)}">${esc(e.context)}</td><td class="col-spk" title="${esc(e.speaker || '')}">${esc(e.speaker || '')}</td><td class="col-en">${esc(e.english.replace(/\\n/g,' ↵ '))}</td><td class="col-orig">${esc(e.original.replace(/\\n/g,' ↵ '))}</td><td class="col-edit">${esc(e.edited.replace(/\\n/g,' ↵ '))}</td><td class="col-stat">${stat}</td>`;

    tr.addEventListener('mousedown', ev => {
      if (ev.button !== 0) return;
      ev.preventDefault();
      if (document.activeElement && document.activeElement !== document.body && document.activeElement.blur) {
        document.activeElement.blur();
      }
      if (ev.shiftKey && S.anchorIdx >= 0) {
        selectRange(S.anchorIdx, i);
      } else if (ev.ctrlKey || ev.metaKey) {
        if (S.selectedIds.has(e.entry_id)) S.selectedIds.delete(e.entry_id); else S.selectedIds.add(e.entry_id);
        S.anchorIdx = i;
        syncRowSelectionUI(e.entry_id);
      } else {
        S.draggingRows = true;
        S.anchorIdx = i;
        S.selectedIds = new Set([e.entry_id]);
        syncRowSelectionUI(e.entry_id);
      }
    });
    tr.addEventListener('mouseenter', () => {
      if (S.draggingRows && S.anchorIdx >= 0) selectRange(S.anchorIdx, i);
    });
    tr.addEventListener('dblclick', () => { $('txtEdit').focus(); $('txtEdit').setSelectionRange($('txtEdit').value.length, $('txtEdit').value.length); });
    tr.addEventListener('contextmenu', ev => {
      ev.preventDefault();
      if (!S.selectedIds.has(e.entry_id)) { S.selectedIds = new Set([e.entry_id]); syncRowSelectionUI(e.entry_id); }
      const cnt = S.selectedIds.size;
      showCtxMenu(ev.clientX, ev.clientY, [
        { label: `✓ Отметить выделенные (${cnt}) как проверенные (Ctrl+D)`, fn: () => setReviewedSelected(true) },
        { label: `✗ Снять проверку (${cnt})`, fn: () => setReviewedSelected(false) },
        { label: `🤖 Отметить как ИИ (${cnt}) (Ctrl+I)`, fn: () => setAiEditedSelected(true) },
        { label: `✗ Снять отметку ИИ (${cnt})`, fn: () => setAiEditedSelected(false) },
        { label: `★ Закладка (${cnt}) (Ctrl+B)`, fn: () => toggleBookmarkSelected() },
        { sep: true },
        { label: `✓ Отметить все видимые (${S.entries.length})`, fn: () => setReviewedVisible(true) },
        { label: `✗ Снять проверку со всех видимых`, fn: () => setReviewedVisible(false) },
      ]);
    });
    frag.appendChild(tr);
  });
  tb.innerHTML = '';
  tb.appendChild(frag);
}
window.addEventListener('mouseup', () => { S.draggingRows = false; });

function rowClass(e) {
  let c = [];
  if (S.selectedIds.has(e.entry_id)) c.push('selected');
  if (e.bookmarked) c.push('bookmark');
  if (e.warning || e.gloss_issues_cnt) c.push('warning');
  if (e.is_modified) c.push('modified');
  if (e.ai_edited && !e.reviewed) c.push('ai-edited');
  if (e.reviewed) c.push('reviewed');
  return c.join(' ');
}
function rowStat(e) {
  let s = [];
  if (e.bookmarked) s.push('★');
  if (e.warning) s.push('⚠');
  else if (e.gloss_issues_cnt) s.push('📖');
  if (e.is_modified) s.push('●');
  if (e.ai_edited && !e.reviewed) s.push('🤖');
  if (e.reviewed) s.push('✓');
  return s.join(' ');
}
function selectRange(i1, i2) {
  const lo = Math.min(i1, i2), hi = Math.max(i1, i2);
  S.selectedIds = new Set();
  for (let k = lo; k <= hi; k++) S.selectedIds.add(S.entries[k].entry_id);
  syncRowSelectionUI(S.entries[i2].entry_id);
}
function selectSingleEntry(eid, scrollIntoView = false) {
  const idx = S.entries.findIndex(e => e.entry_id === eid);
  if (idx < 0) return;
  S.anchorIdx = idx;
  S.selectedIds = new Set([eid]);
  syncRowSelectionUI(eid);
  if (scrollIntoView) {
    const tr = $('entriesBody').querySelector(`tr[data-eid="${CSS.escape(eid)}"]`);
    if (tr) tr.scrollIntoView({ block: 'nearest' });
  }
}
function syncRowSelectionUI(activeEid) {
  $('entriesBody').querySelectorAll('tr').forEach(tr => {
    tr.classList.toggle('selected', S.selectedIds.has(tr.dataset.eid));
  });
  const e = S.entries.find(x => x.entry_id === activeEid);
  if (e) displayEntry(e);
}

function displayEntry(e) {
  S.currentEntryId = e.entry_id;
  const selNote = S.selectedIds.size > 1 ? `  [выделено строк: ${S.selectedIds.size}]` : '';
  const spBadge = $('edSpeaker');
  if (e.speaker) {
    spBadge.textContent = '🗣 ' + e.speaker;
    spBadge.style.display = 'inline-flex';
  } else {
    spBadge.style.display = 'none';
  }
  $('edCtxTitle').textContent = `${S.currentTitle}  —  ${e.context}${selNote}`;
  $('txtEn').value = e.english || '(Английский оригинал не подключён или строка не найдена)';
  $('txtOrig').value = e.original;
  $('txtEdit').value = e.edited;
  $('btnReviewed').classList.toggle('btn-active', !!e.reviewed);
  $('btnAiEdited').classList.toggle('btn-ai-active', !!(e.ai_edited && !e.reviewed));
  $('btnBookmark').classList.toggle('btn-orange', !!e.bookmarked);

  const idx = S.entries.indexOf(e);
  const prev = idx > 0 ? S.entries[idx - 1] : null;
  const next = idx >= 0 && idx < S.entries.length - 1 ? S.entries[idx + 1] : null;
  const prevSp = prev && prev.speaker ? ` (${prev.speaker})` : '';
  const nextSp = next && next.speaker ? ` (${next.speaker})` : '';
  $('btnPrevCtx').textContent = prev ? (`▲ Пред.${prevSp}: ` + prev.edited.replace(/\\n/g, ' ').slice(0, 62)) : '▲ Пред.: (начало)';
  $('btnPrevCtx').onclick = () => prev && selectSingleEntry(prev.entry_id, true);
  $('btnNextCtx').textContent = next ? (`▼ След.${nextSp}: ` + next.edited.replace(/\\n/g, ' ').slice(0, 62)) : '▼ След.: (конец)';
  $('btnNextCtx').onclick = () => next && selectSingleEntry(next.entry_id, true);

  updatePreviewAndFeedback(false);
}

let editTimer = null;
$('txtEdit').addEventListener('input', () => {
  clearTimeout(editTimer);
  editTimer = setTimeout(() => updatePreviewAndFeedback(true), 80);
});
$('pvPreset').addEventListener('change', () => {
  const p = S.presets[$('pvPreset').value];
  if (p) { $('pvW').value = p[0]; $('pvL').value = p[1]; }
  updatePreviewAndFeedback(false);
});
$('pvW').addEventListener('change', () => updatePreviewAndFeedback(false));
$('pvL').addEventListener('change', () => updatePreviewAndFeedback(false));

async function updatePreviewAndFeedback(commitEdit = false) {
  if (!S.currentVpath || !S.currentEntryId) return;
  const text = $('txtEdit').value;
  const width = parseInt($('pvW').value || '50', 10);
  const max_lines = parseInt($('pvL').value || '3', 10);
  try {
    const preset = $('pvPreset').value || '';
    const res = commitEdit
      ? await api('/api/entry/update', { vpath: S.currentVpath, entry_id: S.currentEntryId, edited: text, width, max_lines, preset })
      : await api('/api/entry/preview', { vpath: S.currentVpath, entry_id: S.currentEntryId, text, width, max_lines, preset });

    if (commitEdit) {
      const e = S.entries.find(x => x.entry_id === S.currentEntryId);
      if (e) {
        e.edited = text; e.is_modified = res.is_modified; e.warning = res.warning; e.gloss_issues_cnt = res.gloss_issues.length;
        updateRowDOM(e);
      }
      $('modBadge').textContent = res.modified_count;
    }

    $('edMetrics').textContent = `Симв: ${text.length} | Строк: ${res.lines.length} | UTF-8: ${res.byte_len} Б`;
    renderPreviewInto($('pvHdr'), $('pvHdrText'), $('pvBody'), res, width, max_lines);

    const warns = [];
    if (res.warning) warns.push(res.warning);
    if (res.missing_glyphs) warns.push('⚠ Нет в шрифте игры: ' + res.missing_glyphs);
    for (const g of (res.gloss_issues || []).slice(0, 2)) warns.push('📖 ' + g);
    $('warnText').textContent = warns.join('   ');

    const gp = $('glossPills');
    if (!res.relevant_glossary || !res.relevant_glossary.length) {
      gp.innerHTML = '<span style="color:var(--muted);font-size:11.5px;">Совпадений по глоссарию нет</span>';
    } else {
      gp.innerHTML = '';
      for (const r of res.relevant_glossary) {
        const b = document.createElement('button');
        b.className = 'gloss-pill';
        const gLbl = r.gender === 'm' ? ' (♂)' : r.gender === 'f' ? ' (♀)' : r.gender === 'n' ? ' (⚪)' : '';
        b.textContent = (r.en ? `${r.en} → ${r.ru}` : r.ru) + gLbl;
        b.onclick = () => insertAtCursor($('txtEdit'), r.ru);
        gp.appendChild(b);
      }
    }
  } catch (e) { console.error(e); }
}

function renderPreviewInto(hdrEl, hdrTxtEl, bodyEl, res, w, ml) {
  const effW = res.eff_w || w;
  const effMl = res.eff_ml || ml;
  const tags = [];
  if (res.inline_px) tags.push(`<s${res.inline_px}>`);
  if (res.font_scale_pct && res.font_scale_pct !== 100) tags.push(`шрифт ${res.font_scale_pct}%`);
  const tagNote = tags.length ? ` • ${tags.join(', ')}` : '';

  const issues = [];
  if (res.over_x.length) issues.push(`⚠ За правый край (${res.max_line}/${effW})`);
  if (res.over_y) issues.push(`⚠ За нижний край (${res.lines.length}/${effMl} стр.)`);
  if (issues.length) {
    hdrEl.className = 'preview-hdr err';
    hdrTxtEl.textContent = issues.join(' | ') + tagNote;
  } else {
    hdrEl.className = 'preview-hdr ok';
    hdrTxtEl.textContent = `✓ Помещается (${res.max_line}/${effW} симв., ${res.lines.length}/${effMl} стр.${tagNote})`;
  }

  const fmtLine = (ln, extraCls = '') => {
    let inner = esc(ln);
    if (ln.length > effW) {
      inner = esc(ln.slice(0, effW)) + `<span class="pv-over-x">${esc(ln.slice(effW))}</span>`;
    }
    return `<div class="pv-line${extraCls}">${inner || '&nbsp;'}</div>`;
  };

  const inLines = res.lines.slice(0, effMl);
  const outLines = res.lines.slice(effMl);
  const boxCls = `pv-box${res.over_x.length ? ' over-x' : ''}${res.over_y ? ' over-y' : ''}`;
  const minH = `calc(${effMl} * 1.38em + 4px)`;
  const boxStyle = `width:calc(${effW}ch + 6px);min-height:${minH};`;
  const cap = `граница: ${effW}×${effMl}${res.inline_px ? ` (<s${res.inline_px}>)` : ''}`;

  let html = `<div class="pv-frame"><div class="${boxCls}" style="${boxStyle}">`;
  html += inLines.map(ln => fmtLine(ln)).join('');
  html += `<span class="pv-box-cap">${esc(cap)}</span></div>`;
  if (outLines.length) {
    html += `<div class="pv-below" style="width:calc(${effW}ch + 6px);">`;
    html += outLines.map(ln => fmtLine(ln, ' pv-over-y')).join('');
    html += `</div>`;
  }
  html += `</div>`;
  bodyEl.innerHTML = html;
}

function updateRowDOM(e) {
  const tr = $('entriesBody').querySelector(`tr[data-eid="${CSS.escape(e.entry_id)}"]`);
  if (!tr) return;
  tr.className = rowClass(e);
  tr.querySelector('.col-edit').textContent = e.edited.replace(/\\n/g, ' ↵ ');
  tr.querySelector('.col-stat').textContent = rowStat(e);
}

function insertAtCursor(ta, snippet, moveLeft = 0) {
  const start = ta.selectionStart, end = ta.selectionEnd;
  ta.value = ta.value.slice(0, start) + snippet + ta.value.slice(end);
  const pos = start + snippet.length - moveLeft;
  ta.focus(); ta.setSelectionRange(pos, pos);
  ta.dispatchEvent(new Event('input'));
}

/* Formatting actions */
async function runFormat(action, targetTa = $('txtEdit')) {
  const res = await api('/api/entry/format', {
    text: targetTa.value, action,
    width: parseInt($('pvW').value || '50', 10),
    max_lines: parseInt($('pvL').value || '3', 10),
    preset: $('pvPreset').value || '',
    vpath: S.currentVpath || '',
  });
  targetTa.value = res.text;
  targetTa.dispatchEvent(new Event('input'));
}
document.querySelectorAll('[data-fmt]').forEach(b => b.addEventListener('click', () => runFormat(b.dataset.fmt)));
$('fmtMore').addEventListener('change', () => { if ($('fmtMore').value) { runFormat($('fmtMore').value); $('fmtMore').value = ''; } });
$('btnTypo').addEventListener('click', () => runFormat('typo'));
$('btnInsDash').addEventListener('click', () => insertAtCursor($('txtEdit'), '—'));
$('btnInsQuotes').addEventListener('click', () => insertAtCursor($('txtEdit'), '""', 1));
$('btnReset').addEventListener('click', () => {
  const e = S.entries.find(x => x.entry_id === S.currentEntryId);
  if (e) { $('txtEdit').value = e.original; updatePreviewAndFeedback(true); }
});

/* Column Resizing for main entries table (persisted in localStorage, dblclick to reset) */
(function initTableColResize() {
  const tbl = $('mainEntriesTbl');
  if (!tbl) return;
  const ths = Array.from(tbl.querySelectorAll('thead th'));
  if (ths.length < 2) return;
  const minPx = [34, 70, 60, 100, 100, 100, 48];
  const LS_KEY = 'd2_col_widths_v1';

  function applySaved() {
    try {
      const saved = JSON.parse(localStorage.getItem(LS_KEY) || 'null');
      if (Array.isArray(saved) && saved.length === ths.length && saved.every(v => typeof v === 'number' && v > 0)) {
        saved.forEach((pct, i) => { ths[i].style.width = pct.toFixed(4) + '%'; });
      }
    } catch (_) {}
  }
  function resetWidths() {
    ths.forEach(th => { th.style.width = ''; });
    localStorage.removeItem(LS_KEY);
    toast('Ширина колонок сброшена');
  }
  applySaved();

  for (let i = 0; i < ths.length - 1; i++) {
    const handle = document.createElement('div');
    handle.className = 'col-resizer';
    handle.title = 'Потяните, чтобы изменить ширину (двойной клик — сбросить)';
    handle.addEventListener('dblclick', e => { e.stopPropagation(); resetWidths(); });
    handle.addEventListener('mousedown', e => {
      e.preventDefault();
      e.stopPropagation();
      const totalW = tbl.getBoundingClientRect().width;
      if (totalW <= 0) return;
      const startWidths = ths.map(th => th.getBoundingClientRect().width);
      // Lock all columns to exact % so nothing jumps
      startWidths.forEach((w, idx) => { ths[idx].style.width = (w / totalW * 100).toFixed(4) + '%'; });
      const startX = e.clientX;
      const wL0 = startWidths[i];
      const wR0 = startWidths[i + 1];
      const minL = minPx[i] || 40;
      const minR = minPx[i + 1] || 40;
      handle.classList.add('active');
      document.body.style.cursor = 'col-resize';

      const onMove = ev => {
        let dx = ev.clientX - startX;
        let wL = Math.max(minL, wL0 + dx);
        dx = wL - wL0;
        let wR = Math.max(minR, wR0 - dx);
        dx = wR0 - wR;
        wL = wL0 + dx;
        ths[i].style.width = (wL / totalW * 100).toFixed(4) + '%';
        ths[i + 1].style.width = (wR / totalW * 100).toFixed(4) + '%';
      };
      const onUp = () => {
        handle.classList.remove('active');
        document.body.style.cursor = '';
        window.removeEventListener('mousemove', onMove);
        window.removeEventListener('mouseup', onUp);
        const curTotal = tbl.getBoundingClientRect().width || totalW;
        const pcts = ths.map(th => th.getBoundingClientRect().width / curTotal * 100);
        try { localStorage.setItem(LS_KEY, JSON.stringify(pcts)); } catch (_) {}
      };
      window.addEventListener('mousemove', onMove);
      window.addEventListener('mouseup', onUp);
    });
    ths[i].appendChild(handle);
  }
})();

/* Font zoom */
function setEdFont(px) {
  S.edFs = Math.max(10, Math.min(24, px));
  document.documentElement.style.setProperty('--ed-fs', S.edFs + 'px');
  $('fontSizeLbl').textContent = S.edFs + 'px';
  localStorage.setItem('d2_ed_fs', S.edFs);
}
$('btnFontMinus').addEventListener('click', () => setEdFont(S.edFs - 1));
$('btnFontPlus').addEventListener('click', () => setEdFont(S.edFs + 1));
const savedFs = parseInt(localStorage.getItem('d2_ed_fs') || '14', 10);
if (savedFs) setEdFont(savedFs);

/* Copy buttons */
$('btnCopyEn').onclick = () => { navigator.clipboard.writeText($('txtEn').value); toast('Английский текст скопирован'); };
$('btnCopyOrig').onclick = () => { navigator.clipboard.writeText($('txtOrig').value); toast('Исходный RU скопирован'); };
$('btnCopyEdit').onclick = () => { navigator.clipboard.writeText($('txtEdit').value); toast('Перевод скопирован'); };

/* Review & Bookmark (single, multi-selected, visible, or nav-tree scopes) */
async function setReviewedSelected(state) {
  if (!S.currentVpath || !S.selectedIds.size) return;
  const ids = Array.from(S.selectedIds);
  const res = await api('/api/review', { vpath: S.currentVpath, entry_ids: ids, state });
  for (const id of ids) {
    const e = S.entries.find(x => x.entry_id === id);
    if (e) {
      e.reviewed = state;
      if (state) e.ai_edited = false;
      updateRowDOM(e);
    }
  }
  const cur = S.entries.find(x => x.entry_id === S.currentEntryId);
  if (cur) {
    $('btnReviewed').classList.toggle('btn-active', !!cur.reviewed);
    $('btnAiEdited').classList.toggle('btn-ai-active', !!(cur.ai_edited && !cur.reviewed));
  }
  if (ids.length > 1) toast((state ? 'Отмечено проверенными: ' : 'Снята проверка: ') + ids.length);
  await loadEntries(true);
  await loadNav(S.navTab);
  await refreshState();
}
async function setReviewedVisible(state) {
  if (!S.currentVpath || !S.entries.length) return;
  const ids = S.entries.map(e => e.entry_id);
  await api('/api/review', { vpath: S.currentVpath, entry_ids: ids, state });
  toast((state ? 'Отмечено проверенными: ' : 'Снята проверка: ') + ids.length);
  await loadEntries(true);
  await loadNav(S.navTab);
  await refreshState();
}
async function toggleReviewedSelected() {
  const sel = S.entries.filter(e => S.selectedIds.has(e.entry_id));
  if (!sel.length) return;
  const target = sel.some(e => !e.reviewed);
  await setReviewedSelected(target);
}
async function setAiEditedSelected(state) {
  if (!S.currentVpath || !S.selectedIds.size) return;
  const ids = Array.from(S.selectedIds);
  await api('/api/ai_edited', { vpath: S.currentVpath, entry_ids: ids, state });
  for (const id of ids) {
    const e = S.entries.find(x => x.entry_id === id);
    if (e) {
      e.ai_edited = state;
      if (state) e.reviewed = false;
      updateRowDOM(e);
    }
  }
  const cur = S.entries.find(x => x.entry_id === S.currentEntryId);
  if (cur) {
    $('btnAiEdited').classList.toggle('btn-ai-active', !!(cur.ai_edited && !cur.reviewed));
    $('btnReviewed').classList.toggle('btn-active', !!cur.reviewed);
  }
  if (ids.length > 1) toast((state ? 'Отмечено как ИИ: ' : 'Снята отметка ИИ: ') + ids.length);
  if ($('fAi').checked) await loadEntries(true);
  await loadNav(S.navTab);
  await refreshState();
}
async function toggleAiEditedSelected() {
  const sel = S.entries.filter(e => S.selectedIds.has(e.entry_id));
  if (!sel.length) return;
  const target = sel.some(e => !e.ai_edited);
  await setAiEditedSelected(target);
}
async function toggleBookmarkSelected() {
  if (!S.currentVpath || !S.selectedIds.size) return;
  const sel = S.entries.filter(e => S.selectedIds.has(e.entry_id));
  const target = sel.some(e => !e.bookmarked);
  const ids = sel.map(e => e.entry_id);
  await api('/api/bookmark', { vpath: S.currentVpath, entry_ids: ids, state: target });
  for (const e of sel) { e.bookmarked = target; updateRowDOM(e); }
  const cur = S.entries.find(x => x.entry_id === S.currentEntryId);
  if (cur) $('btnBookmark').classList.toggle('btn-orange', !!cur.bookmarked);
}
async function markScopes(scopes, state, only_cyr) {
  const res = await api('/api/review', { scopes, state, only_cyr });
  toast(`${state ? 'Отмечено проверенными' : 'Снята проверка'}: ${res.changed} строк`);
  await loadNav(S.navTab);
  if (S.currentVpath) await loadEntries(true);
  await refreshState();
}

$('btnReviewed').onclick = toggleReviewedSelected;
$('btnAiEdited').onclick = toggleAiEditedSelected;
$('btnBookmark').onclick = toggleBookmarkSelected;
$('btnNext').onclick = async () => {
  await updatePreviewAndFeedback(true);
  const idx = S.entries.findIndex(e => e.entry_id === S.currentEntryId);
  if (idx >= 0 && idx < S.entries.length - 1) selectSingleEntry(S.entries[idx + 1].entry_id, true);
};

/* Word Modal */
async function syncWordModal() {
  const w = parseInt($('pvW').value || '50', 10);
  const ml = parseInt($('pvL').value || '3', 10);
  const preset = $('pvPreset').value || '';
  const res = await api('/api/entry/preview', {
    vpath: S.currentVpath, entry_id: S.currentEntryId, text: $('wmText').value,
    width: w, max_lines: ml, preset,
  });
  renderPreviewInto($('wmPvHdr'), $('wmPvHdr'), $('wmPvBody'), res, w, ml);
}
$('btnWordModal').onclick = () => {
  if (!S.currentEntryId) return;
  const _curE = S.entries.find(x => x.entry_id === S.currentEntryId);
  $('wmTitle').textContent = '⛶ ' + (_curE && _curE.speaker ? `[${_curE.speaker}] ` : '') + $('edCtxTitle').textContent;
  $('wmText').value = $('txtEdit').value;
  $('wordModal').classList.add('open');
  syncWordModal();
  $('wmText').focus();
};
$('wmText').addEventListener('input', () => { clearTimeout(editTimer); editTimer = setTimeout(syncWordModal, 80); });
document.querySelectorAll('[data-wmfmt]').forEach(b => b.onclick = async () => { await runFormat(b.dataset.wmfmt, $('wmText')); syncWordModal(); });
$('wmSaveClose').onclick = async () => {
  $('txtEdit').value = $('wmText').value;
  $('wordModal').classList.remove('open');
  await updatePreviewAndFeedback(true);
};
async function wmStep(delta) {
  $('txtEdit').value = $('wmText').value;
  await updatePreviewAndFeedback(true);
  const idx = S.entries.findIndex(e => e.entry_id === S.currentEntryId);
  const ni = idx + delta;
  if (ni >= 0 && ni < S.entries.length) {
    selectSingleEntry(S.entries[ni].entry_id, true);
    const _curE = S.entries.find(x => x.entry_id === S.currentEntryId);
  $('wmTitle').textContent = '⛶ ' + (_curE && _curE.speaker ? `[${_curE.speaker}] ` : '') + $('edCtxTitle').textContent;
    $('wmText').value = S.entries[ni].edited;
    syncWordModal();
  }
}
$('wmPrev').onclick = () => wmStep(-1);
$('wmNext').onclick = () => wmStep(1);
$('wordModal').addEventListener('click', e => { if (e.target === $('wordModal')) $('wmSaveClose').click(); });

/* Layout-independent Hotkeys (event.code works on ANY Windows language: RU / EN / KZ / UA!) */
window.addEventListener('keydown', e => {
  const ctrl = e.ctrlKey || e.metaKey;
  if (ctrl && !e.altKey) {
    if (e.code === 'KeyS') { e.preventDefault(); $('btnSaveAll').click(); return; }
    if (e.code === 'KeyD') { e.preventDefault(); toggleReviewedSelected(); return; }
    if (e.code === 'KeyI') { e.preventDefault(); toggleAiEditedSelected(); return; }
    if (e.code === 'KeyB') { e.preventDefault(); toggleBookmarkSelected(); return; }
    if (e.code === 'KeyT') { e.preventDefault(); runFormat('typo'); return; }
    if (e.code === 'KeyF' && !e.shiftKey) { e.preventDefault(); $('strFilter').focus(); $('strFilter').select(); return; }
    if (e.code === 'KeyF' && e.shiftKey) { e.preventDefault(); document.querySelector('[data-ws="search"]').click(); $('gsFind').focus(); return; }
    if (e.code === 'Enter') { e.preventDefault(); $('btnNext').click(); return; }
  }
  const isWordOpen = $('wordModal').classList.contains('open');
  const ae = document.activeElement;
  const inEditable = ae && (ae.tagName === 'TEXTAREA' || ae.tagName === 'INPUT' || ae.tagName === 'SELECT' || ae.isContentEditable);

  if (e.code === 'Escape') {
    if (isWordOpen) { e.preventDefault(); $('wmSaveClose').click(); return; }
    if (inEditable && ae.blur) { ae.blur(); return; }
  }

  // Alt+↑/↓ или Ctrl+↑/↓ работают всегда (даже когда курсор внутри поля редактирования или Word-модалки)
  if ((e.altKey || ctrl) && (e.code === 'ArrowDown' || e.code === 'ArrowUp')) {
    e.preventDefault();
    const delta = e.code === 'ArrowDown' ? 1 : -1;
    if (isWordOpen) { wmStep(delta); return; }
    if (!S.entries.length) return;
    const idx = S.entries.findIndex(x => x.entry_id === S.currentEntryId);
    const ni = idx < 0 ? 0 : Math.max(0, Math.min(S.entries.length - 1, idx + delta));
    selectSingleEntry(S.entries[ni].entry_id, true);
    return;
  }

  // Обычные стрелки ↑/↓ (и Shift+↑/↓, PageUp/PageDown) когда фокус не в текстовом поле
  if (!inEditable && !isWordOpen && !ctrl && !e.altKey && S.entries.length) {
    if (e.code === 'ArrowDown' || e.code === 'ArrowUp' || e.code === 'PageDown' || e.code === 'PageUp') {
      e.preventDefault();
      const step = (e.code === 'PageDown' ? 12 : e.code === 'PageUp' ? -12 : e.code === 'ArrowDown' ? 1 : -1);
      const curIdx = S.entries.findIndex(x => x.entry_id === S.currentEntryId);
      const nextIdx = curIdx < 0 ? 0 : Math.max(0, Math.min(S.entries.length - 1, curIdx + step));
      if (e.shiftKey && S.anchorIdx >= 0) {
        selectRange(S.anchorIdx, nextIdx);
        const tr = $('entriesBody').querySelector(`tr[data-eid="${CSS.escape(S.entries[nextIdx].entry_id)}"]`);
        if (tr) tr.scrollIntoView({ block: 'nearest' });
      } else {
        selectSingleEntry(S.entries[nextIdx].entry_id, true);
      }
      return;
    }
  }
});

/* Context Menu */
function showCtxMenu(x, y, items) {
  const m = $('ctxMenu');
  m.innerHTML = '';
  for (const it of items) {
    if (it.sep) { const s = document.createElement('div'); s.className = 'ctx-menu-sep'; m.appendChild(s); continue; }
    const d = document.createElement('div');
    d.className = 'ctx-menu-item';
    d.textContent = it.label;
    d.onclick = () => { m.style.display = 'none'; it.fn(); };
    m.appendChild(d);
  }
  m.style.display = 'block';
  const rect = m.getBoundingClientRect();
  m.style.left = Math.min(x, window.innerWidth - rect.width - 8) + 'px';
  m.style.top = Math.min(y, window.innerHeight - rect.height - 8) + 'px';
}
window.addEventListener('click', () => { $('ctxMenu').style.display = 'none'; });

/* Top Buttons & Tools */
$('btnSaveAll').onclick = async () => {
  try {
    if (editTimer) { clearTimeout(editTimer); editTimer = null; await updatePreviewAndFeedback(true); }
    setStatus('Сохранение RU_MOD.p3a и YAML...');
    const r = await api('/api/save_all', {});
    toast(`Сохранено! P3A: ${r.p3a_saved}, YAML: ${r.yaml_saved}`);
    setStatus(`Сохранено! Обновлено файлов в P3A: ${r.p3a_saved}, YAML: ${r.yaml_saved}.`);
    await refreshState();
    await loadNav(S.navTab);
    if (S.currentVpath) await loadEntries(true);
  } catch (e) { toast(e.message, 'err'); }
};
$('btnSteam').onclick = async () => { try { await api('/api/launch_steam', {}); toast('Запуск игры в Steam...'); } catch (e) { toast(e.message, 'err'); } };

$('btnOpenModFolder').onclick = async () => { try { const r = await api('/api/open_mod', { pick: 'folder' }); if (r.opened) { toast('Мод открыт!'); await refreshState(); await loadNav(S.navTab); } } catch (e) { toast(e.message, 'err'); } };
$('btnOpenModFile').onclick = async () => { try { const r = await api('/api/open_mod', { pick: 'file' }); if (r.opened) { toast('Файл открыт!'); await refreshState(); await loadNav(S.navTab); } } catch (e) { toast(e.message, 'err'); } };
$('btnConnectEnFolder').onclick = async () => { try { const r = await api('/api/connect_en', { pick: 'folder' }); if (r.connected) { toast(`EN подключён (${r.n_p3a} P3A / ${r.n_yaml} YAML)`); await refreshState(); if (S.currentVpath) await loadEntries(true); } } catch (e) { toast(e.message, 'err'); } };
$('btnConnectEnFile').onclick = async () => { try { const r = await api('/api/connect_en', { pick: 'file' }); if (r.connected) { toast(`EN подключён (${r.n_p3a} P3A / ${r.n_yaml} YAML)`); await refreshState(); if (S.currentVpath) await loadEntries(true); } } catch (e) { toast(e.message, 'err'); } };
$('btnExportMod').onclick = async () => { try { const r = await api('/api/export_mod', { pick: true }); if (r.exported) toast(`Скопировано файлов: ${r.files.length}`); } catch (e) { toast(e.message, 'err'); } };

$('btnApplyGameFont').onclick = async () => {
  try {
    const r = await api('/api/game_font', { scale_pct: parseInt($('gameFontScale').value || '100', 10) });
    toast(`Масштаб шрифта игры сохранён: ${r.scale_pct}% (нажмите «Сохранить» для записи в мод)`);
    await refreshState();
    if (S.currentEntryId) updatePreviewAndFeedback(false);
  } catch (e) { toast(e.message, 'err'); }
};
$('btnSaveBookFont').onclick = async () => {
  try {
    const bpx = parseInt($('bookFontPx').value || '20', 10);
    const r = await api('/api/game_font', { book_font_size_px: bpx });
    toast(r.book_font_size_px > 0 ? `Шрифт книг и газет сохранён: <s${r.book_font_size_px}>` : 'Авто-размер книг отключён и сохранён');
    await refreshState();
    if (S.currentEntryId) updatePreviewAndFeedback(false);
  } catch (e) { toast(e.message, 'err'); }
};
$('btnApplyBookFontAll').onclick = async () => {
  try {
    const bpx = parseInt($('bookFontPx').value || '20', 10);
    const r = await api('/api/game_font', { book_font_size_px: bpx, apply_books_all: true });
    toast(`Применено ${r.book_font_size_px > 0 ? '<s' + r.book_font_size_px + '>' : 'сброс'} к книгам: ${r.changed}/${r.checked} стр.`);
    await refreshState();
    if (S.currentVpath) await loadEntries(true);
  } catch (e) { toast(e.message, 'err'); }
};
$('btnReflowBooks').onclick = async () => {
  try {
    const r = await api('/api/game_font', { reflow_books: true });
    toast(`Переверстано страниц книг: ${r.changed}/${r.checked}`);
    await refreshState();
  } catch (e) { toast(e.message, 'err'); }
};
document.querySelectorAll('[data-io]').forEach(b => b.onclick = async () => {
  try {
    const r = await api('/api/io', { action: b.dataset.io, vpath: S.currentVpath });
    if (r.message) toast(r.message);
    await refreshState();
    await loadNav(S.navTab);
    if (S.currentVpath) await loadEntries(true);
  } catch (e) { toast(e.message, 'err'); }
});

/* Global Search & Symbol Replace */
async function runGlobalSearch(apply) {
  const q = $('gsFind').value;
  if (!q) return;
  try {
    $('gsStatus').textContent = 'Поиск по всем файлам...';
    const r = await api('/api/search_global', {
      query: q, replace_with: $('gsRepl').value, apply,
      case_sensitive: $('gsCase').checked, regex: $('gsRegex').checked,
      whole_word: $('gsWhole').checked, in_en: $('gsEn').checked,
    });
    $('gsStatus').textContent = apply ? `Заменено строк: ${r.replaced}` : `Найдено совпадений: ${r.total} (показано до 500)`;
    const tb = $('gsBody'); tb.innerHTML = '';
    for (const h of r.hits) {
      const tr = document.createElement('tr');
      tr.innerHTML = `<td>${esc(h.vpath)}</td><td class="col-ctx">${esc(h.context)}</td><td>${esc(h.text)}</td>`;
      tr.onclick = async () => {
        document.querySelector('[data-ws="editor"]').click();
        await openNavItem({ vpath: h.vpath, func_name: null, entry_ids: null, title: h.vpath, label: h.vpath }, h.entry_id);
      };
      tb.appendChild(tr);
    }
    if (apply) { toast(`Заменено строк: ${r.replaced}`); await refreshState(); }
  } catch (e) { toast(e.message, 'err'); }
}
$('btnGsFind').onclick = () => runGlobalSearch(false);
$('btnGsApply').onclick = () => runGlobalSearch(true);

async function runSymReplace(dry_run) {
  try {
    const r = await api('/api/symbol_replace', { pairs_str: $('symPairs').value, dry_run });
    $('symStatus').textContent = `${dry_run ? 'Предпросмотр' : 'Применено'}: замен ${r.hits}, строк ${r.entries}, файлов ${r.files}.`;
    if (!dry_run) { toast(`Заменено символов: ${r.hits}`); await refreshState(); }
  } catch (e) { toast(e.message, 'err'); }
}
$('btnSymPreview').onclick = () => runSymReplace(true);
$('btnSymApply').onclick = () => runSymReplace(false);

/* Glossary */
async function loadGlossary() {
  try {
    const r = await api('/api/glossary');
    const tb = $('glossBody'); tb.innerHTML = '';
    r.rules.forEach((ru, i) => {
      const g = ru.gender || '';
      const gCls = g ? ` g-${g}` : '';
      const tr = document.createElement('tr');
      tr.innerHTML = `<td style="color:var(--en);">${esc(ru.en_term)}</td><td style="color:var(--green);">${esc(ru.correct_ru)}</td><td><select class="select-sm gl-gender-sel${gCls}"><option value="">—</option><option value="m">♂ Мужской</option><option value="f">♀ Женский</option><option value="n">⚪ Нейтр.</option></select></td><td>${esc((ru.wrong_variants||[]).join(', '))}</td><td><button class="btn btn-sm btn-ghost">✕</button></td>`;
      const sel = tr.querySelector('select');
      sel.value = g;
      sel.onchange = async () => {
        const nv = sel.value;
        sel.className = 'select-sm gl-gender-sel' + (nv ? ` g-${nv}` : '');
        try { await api('/api/glossary/update', { index: i, gender: nv }); } catch (e) { toast(e.message, 'err'); }
      };
      tr.querySelector('button').onclick = async () => { await api('/api/glossary/delete', { index: i }); loadGlossary(); };
      tb.appendChild(tr);
    });
  } catch (e) { console.error(e); }
}
$('btnGlossAdd').onclick = async () => {
  try {
    await api('/api/glossary/add', { en_term: $('glEn').value.trim(), correct_ru: $('glRu').value.trim(), wrong: $('glWrong').value.trim(), gender: $('glGender').value });
    $('glEn').value = ''; $('glRu').value = ''; $('glWrong').value = ''; $('glGender').value = '';
    toast('Термин добавлен'); loadGlossary();
  } catch (e) { toast(e.message, 'err'); }
};
$('btnGlossAutofill').onclick = async () => {
  try { const r = await api('/api/glossary/autofill', {}); toast(`Добавлено имён из t_name.tbl: ${r.added}`); loadGlossary(); } catch (e) { toast(e.message, 'err'); }
};
$('btnGlossAudit').onclick = async () => {
  try {
    toast('Выполняется аудит глоссария...');
    const r = await api('/api/glossary/audit', {});
    $('glossAuditCard').style.display = 'flex';
    $('glossAuditCnt').textContent = r.issues.length;
    const tb = $('glossAuditBody'); tb.innerHTML = '';
    for (const it of r.issues.slice(0, 500)) {
      const tr = document.createElement('tr');
      tr.innerHTML = `<td>${esc(it.vpath)}</td><td class="col-ctx">${esc(it.context)}</td><td style="color:var(--yellow);">${esc(it.message)}</td>`;
      tr.onclick = async () => {
        document.querySelector('[data-ws="editor"]').click();
        await openNavItem({ vpath: it.vpath, func_name: null, entry_ids: null, title: it.vpath, label: it.vpath }, it.entry_id);
      };
      tb.appendChild(tr);
    }
  } catch (e) { toast(e.message, 'err'); }
};

/* Init */
(async () => {
  await refreshState();
  await loadNav('story');
  setStatus('Готово! Выберите главу, NPC, книгу или файл слева.');
})();
</script>
</body>
</html>"""


_PICKER_SUBPROC_CODE = """
import json, sys
try:
    if sys.platform == "win32":
        import ctypes
        try:
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
        except Exception:
            pass
    cfg = json.loads(sys.stdin.read() or "{}")
    mode = cfg.get("mode", "")
    title = cfg.get("title", "")
    ft = [tuple(x) for x in (cfg.get("filetypes") or [["Все файлы", "*.*"]])]
    import tkinter as tk
    from tkinter import filedialog
    root = tk.Tk()
    root.withdraw()
    try:
        root.attributes("-topmost", True)
        root.lift()
        root.focus_force()
    except Exception:
        pass
    if mode == "folder":
        res = filedialog.askdirectory(parent=root, title=title or "Выберите папку")
    elif mode == "open_file":
        res = filedialog.askopenfilename(parent=root, title=title or "Выберите файл", filetypes=ft)
    elif mode == "save_file":
        res = filedialog.asksaveasfilename(parent=root, title=title or "Сохранить файл", filetypes=ft)
    else:
        res = ""
    try:
        root.destroy()
    except Exception:
        pass
    sys.stdout.write(res or "")
    sys.stdout.flush()
except Exception:
    pass
"""


def _native_pick_dialog(mode: str, title: str = "", filetypes=None) -> str:
    """Открывает нативный диалог выбора папки/файла в отдельном изолированном процессе (безопасно для потоков Windows)."""
    payload = json.dumps({
        "mode": mode,
        "title": title or "",
        "filetypes": [list(x) for x in (filetypes or [("Все файлы", "*.*")])],
    }, ensure_ascii=False)
    env = os.environ.copy()
    env["PYTHONUTF8"] = "1"
    env["PYTHONIOENCODING"] = "utf-8"
    kwargs: Dict[str, Any] = {
        "input": payload.encode("utf-8"),
        "capture_output": True,
        "env": env,
    }
    if sys.platform == "win32" and hasattr(subprocess, "CREATE_NO_WINDOW"):
        kwargs["creationflags"] = subprocess.CREATE_NO_WINDOW
    try:
        proc = subprocess.run([sys.executable, "-c", _PICKER_SUBPROC_CODE], **kwargs)
        return proc.stdout.decode("utf-8", errors="replace").strip()
    except Exception:
        return ""


class EditorWebState:
    """Потокобезопасное состояние проекта для локального веб-сервера редактора."""

    def __init__(self, initial_path: Optional[str] = None) -> None:
        self.lock = threading.RLock()
        self.project = TranslationProject()
        self.app_config: Dict[str, Any] = load_app_config()
        self.mod_path_str: str = ""
        self._bg_running: bool = False
        self.cid_to_name: Dict[int, str] = {}
        self._speaker_cache: Dict[str, Dict[str, str]] = {}
        self.book_font_size_px: int = int(self.app_config.get("book_font_size_px", 20))

        # Автооткрытие последнего мода
        target: Optional[Path] = None
        if initial_path and Path(initial_path).exists():
            target = Path(initial_path)
        else:
            saved = self.app_config.get("last_mod_path", "")
            if saved and Path(saved).exists():
                target = Path(saved)
            else:
                here = Path(__file__).resolve().parent
                for cand in (here / "mods" / "RU_MOD.p3a", here / "RU_MOD.p3a", here / "Trails through Daybreak 2"):
                    if cand.exists():
                        target = cand
                        break
        if target is not None:
            try:
                self.open_mod(target)
            except Exception:
                pass

    def open_mod(self, target: Path) -> Dict[str, Any]:
        with self.lock:
            n_dat, n_tbl, n_yaml = self.project.open_path(target)
            self.project.load_progress_state()
            self._speaker_cache.clear()
            self._load_character_names()
            saved_sc = int(self.app_config.get("game_font_scale_pct", 100))
            if 70 <= saved_sc <= 130 and saved_sc != 100:
                self.project.game_font.scale_pct = saved_sc
                self.project.game_font.modified = True
            self.mod_path_str = str(target.resolve())
            self.app_config["last_mod_path"] = self.mod_path_str
            save_app_config(self.app_config)

            # Автоподключение EN из сохранённого пути, папки мода или Steam
            en_cand: Optional[Path] = None
            saved_en = self.app_config.get("last_en_path", "")
            if saved_en and Path(saved_en).exists():
                en_cand = Path(saved_en)
            elif self.project.root_dir and self.project.root_dir.is_dir():
                rd = self.project.root_dir
                for cd in ([rd, rd.parent] if rd.name.lower() == "mods" else [rd]):
                    if any("ru_mod" not in p.name.lower() and not p.name.lower().endswith(".bak") for p in cd.glob("*.p3a")):
                        en_cand = cd
                        break
            if en_cand is None:
                en_cand = _find_steam_daybreak2_dir()

        def _bg() -> None:
            if en_cand is not None:
                try:
                    with self.lock:
                        self.project.connect_english_source(en_cand)
                        self.app_config["last_en_path"] = str(en_cand.resolve())
                        save_app_config(self.app_config)
                except Exception:
                    pass
            try:
                self.project.build_chronology_index()
            except Exception:
                pass
            try:
                self.project.compute_all_file_counts()
            except Exception:
                pass

        threading.Thread(target=_bg, daemon=True).start()
        return {"opened": True, "n_dat": n_dat, "n_tbl": n_tbl, "n_yaml": n_yaml, "path": self.mod_path_str}

    def is_scope_done(self, vpath: str, func_name: Optional[str] = None, entry_ids: Optional[Set[str]] = None) -> bool:
        mf = self.project.files.get(vpath)
        if mf is None:
            return False
        if mf.entries is None:
            if entry_ids is not None:
                sr = self.project.saved_reviewed.get(vpath)
                return bool(entry_ids and sr and entry_ids.issubset(sr))
            rc = self.project.file_review_cache.get(vpath)
            if rc is None:
                return False
            return (func_name in rc[2]) if func_name is not None else rc[3]
        if entry_ids is not None:
            scope = [e for e in mf.entries if e.entry_id in entry_ids]
        elif func_name is not None:
            scope = [e for e in mf.entries if e.func_name == func_name]
        else:
            scope = mf.entries
        if not scope:
            return False
        cyr = [e for e in scope if has_cyrillic(e.original) or has_cyrillic(e.edited)]
        target = cyr if cyr else scope
        return all(e.reviewed for e in target)

    def has_scope_ai_edited(self, vpath: str, func_name: Optional[str] = None, entry_ids: Optional[Set[str]] = None) -> bool:
        """Возвращает True, если в указанном разделе/файле есть хотя бы одна активная синяя отметка «🤖 ИИ»."""
        mf = self.project.files.get(vpath)
        if mf is None:
            return False
        if mf.entries is None:
            sa = self.project.saved_ai_edited.get(vpath)
            if not sa:
                return False
            sr = self.project.saved_reviewed.get(vpath)
            active = (sa - sr) if sr else sa
            if not active:
                return False
            if entry_ids is not None:
                return bool(entry_ids & active)
            if func_name is not None:
                prefix = f"{func_name}::"
                return any(k.startswith(prefix) for k in active)
            return True
        if entry_ids is not None:
            scope = [e for e in mf.entries if e.entry_id in entry_ids]
        elif func_name is not None:
            scope = [e for e in mf.entries if e.func_name == func_name]
        else:
            scope = mf.entries
        return any(e.ai_edited and not e.reviewed for e in scope)

    def _load_character_names(self) -> None:
        """Загружает таблицу ID -> имя персонажа из table_en/t_name.tbl для отображения говорящего."""
        self.cid_to_name.clear()
        p = self.project
        if not p.p3a:
            return
        t_name_vp = next((vp for vp in p.ordered_paths if vp.lower().endswith("t_name.tbl")), None)
        if not t_name_vp:
            return
        try:
            raw = p.p3a.read_file(t_name_vp)
            if len(raw) < 0x58 or raw[:4] != b"#TBL":
                return
            data_off, rec_size, rec_cnt = struct.unpack_from("<III", raw, 8 + 0x44)
            str_base = data_off + rec_cnt * rec_size
            for r in range(rec_cnt):
                ro = data_off + r * rec_size
                if ro + 16 > len(raw):
                    break
                cid = struct.unpack_from("<H", raw, ro)[0]
                if cid in self.cid_to_name:
                    continue
                nptr = struct.unpack_from("<Q", raw, ro + 8)[0]
                if str_base <= nptr < len(raw):
                    end = raw.find(b"\x00", nptr)
                    if end > nptr:
                        name = raw[nptr:end].decode("utf-8", errors="replace").strip()
                        if name:
                            self.cid_to_name[cid] = name
        except Exception:
            pass

    def get_speakers_for_file(self, vpath: str, mf: ManagedFile) -> Dict[str, str]:
        """Возвращает словарь entry_id -> имя говорящего для .dat-скриптов (из байткода #scp, t_name.tbl и chr_set_display_name)."""
        if vpath in self._speaker_cache:
            return self._speaker_cache[vpath]
        result: Dict[str, str] = {}
        if not vpath.lower().endswith(".dat") or not self.project.p3a or not mf.entries:
            self._speaker_cache[vpath] = result
            return result
        try:
            raw = self.project.p3a.read_file(vpath)
        except Exception:
            self._speaker_cache[vpath] = result
            return result
        cid_map = self.cid_to_name
        raw_len = len(raw)

        # 1. Находим индекс функции chr_set_display_name в заголовке #scp (если есть)
        # и собираем динамические имена NPC: (func_name, cid) -> [(pos, name), ...] + file-level fallback
        set_name_idx: Optional[int] = None
        if raw_len >= 24 and raw[:4] == b"#scp":
            _, func_off, func_cnt, _, _, _ = struct.unpack_from("<4sIIIII", raw, 0)
            for i in range(func_cnt):
                base = func_off + i * 32
                if base + 32 > raw_len:
                    break
                nt = struct.unpack_from("<I", raw, base + 28)[0]
                if (nt >> 30) == 3:
                    noff = nt & 0x3FFFFFFF
                    if 0 < noff < raw_len:
                        end = raw.find(b"\x00", noff)
                        if end > noff and raw[noff:end] == b"chr_set_display_name":
                            set_name_idx = i
                            break

        dyn_by_func: Dict[Tuple[str, int], List[Tuple[int, str]]] = {}
        dyn_file: Dict[int, str] = {}
        if set_name_idx is not None:
            call_sig = b"\x0c" + struct.pack("<H", set_name_idx)
            for e in mf.entries:
                if e.scp_slots or not e.locations:
                    continue
                nm = (e.edited or e.original).strip()
                if not nm or nm.startswith("<") or len(nm) > 64:
                    continue
                for loc in e.locations:
                    cur = loc + 4
                    limit = min(raw_len - 3, cur + 32)
                    cid_val: Optional[int] = None
                    while cur < limit:
                        op = raw[cur]
                        if op == 0x26 and cur + 3 <= raw_len:
                            cur += 3
                            continue
                        if op == 0x00 and cur + 6 <= raw_len and raw[cur + 1] in (0x01, 0x02, 0x03, 0x04, 0x05, 0x06):
                            if (raw[cur + 5] & 0xC0) == 0x40:
                                cid_val = struct.unpack_from("<I", raw, cur + 2)[0] & 0x3FFFFFFF
                            cur += 6
                            continue
                        if raw[cur : cur + 3] == call_sig and cid_val is not None:
                            dyn_by_func.setdefault((e.func_name, cid_val), []).append((loc, nm))
                            if cid_val not in dyn_file or e.func_name.startswith(("Init", "TK_npc_setting")):
                                dyn_file[cid_val] = nm
                        break
            for lst in dyn_by_func.values():
                lst.sort(key=lambda x: x[0])

        # Fallback-карта имён NPC из индекса диалогов (TK_*) для редких случаев 0xFFFE
        npc_func_names: Dict[str, str] = {}
        for nd in self.project.npc_dialogs:
            if nd.vpath == vpath and nd.npc_func and nd.npc_display:
                npc_func_names[nd.npc_func] = nd.npc_display

        def _resolve_cid_name(fname: str, pos: int, cid: int) -> str:
            # 1. Динамическое имя из chr_set_display_name в этой же функции (последнее до pos)
            flist = dyn_by_func.get((fname, cid))
            if flist:
                chosen = ""
                for cpos, cnm in flist:
                    if cpos <= pos:
                        chosen = cnm
                    else:
                        break
                if chosen:
                    return chosen
            # 2. Таблица имён персонажей и NPC (table_en/t_name.tbl)
            nm = cid_map.get(cid, "")
            if nm:
                return nm
            # 3. Динамическое имя на уровне файла (Init / TK_npc_setting_*)
            return dyn_file.get(cid, "")

        for e in mf.entries:
            if e.scp_slots:
                last_pos = max(e.scp_slots)
            elif e.locations:
                last_pos = e.locations[0]
            else:
                continue
            if last_pos <= 0:
                continue
            cur = last_pos + 4
            limit = min(raw_len - 3, cur + 128)
            last_push_val = None
            last_push_tag = None
            while cur < limit:
                op = raw[cur]
                if op == 0x26 and cur + 3 <= raw_len:
                    cur += 3
                    continue
                if op == 0x24 and raw[cur + 1] == 0x05 and raw[cur + 2] in (0x00, 0x01, 0x04, 0x05, 0x06, 0x07, 0x08, 0x0D):
                    cmd = raw[cur + 2]
                    sp = ""
                    if cmd == 0x0D:
                        sp = "Титр"
                    elif last_push_tag == 0x40 and last_push_val is not None:
                        if last_push_val in (0xFFFE, 0x3FFFFFFE):
                            sp = npc_func_names.get(e.func_name, "NPC")
                        elif last_push_val in (0xFFFF, 0x3FFFFFFF):
                            sp = "Рассказчик"
                        else:
                            sp = _resolve_cid_name(e.func_name, last_pos, last_push_val)
                    elif last_push_tag == 0xC0 and last_push_val is not None and last_push_val < raw_len:
                        end = raw.find(b"\x00", last_push_val)
                        if end > last_push_val:
                            s = raw[last_push_val:end].decode("utf-8", errors="replace").strip()
                            if s and not s.startswith("<"):
                                sp = s
                    if sp:
                        result[e.entry_id] = sp
                    break
                if op == 0x00 and cur + 6 <= raw_len and raw[cur + 1] in (0x01, 0x02, 0x03, 0x04, 0x05, 0x06):
                    last_push_tag = raw[cur + 5] & 0xC0
                    last_push_val = struct.unpack_from("<I", raw, cur + 2)[0] & 0x3FFFFFFF
                    cur += 6
                    continue
                break
        self._speaker_cache[vpath] = result
        return result

    def get_state_dict(self) -> Dict[str, Any]:
        with self.lock:
            rev_all, tot_all, rev_cyr, tot_cyr, ready = self.project.overall_review_stats()
            ai_all, ai_cyr = self.project.overall_ai_stats()
            es = self.project.en_store
            gf = self.project.game_font
            return {
                "loaded": bool(self.project.files),
                "mod_path": self.mod_path_str,
                "chronology_ready": self.project.chronology_ready,
                "totals_ready": ready,
                "modified_count": self.project.total_modified_entries(),
                "overall": {
                    "rev_all": rev_all,
                    "tot_all": tot_all,
                    "rev_cyr": rev_cyr,
                    "tot_cyr": tot_cyr,
                    "pct_all": format_review_pct(rev_all, tot_all, detailed=True),
                    "pct_cyr": format_review_pct(rev_cyr, tot_cyr, detailed=True),
                    "ai_all": ai_all,
                    "ai_cyr": ai_cyr,
                    "ai_pct_all": format_review_pct(ai_all, tot_all, detailed=True),
                    "ai_pct_cyr": format_review_pct(ai_cyr, tot_cyr, detailed=True),
                },
                "en": {
                    "loaded": es.is_loaded,
                    "n_p3a": len(es.p3a_index),
                    "n_yaml": len(es.yaml_files),
                    "needs_zstd": es.needs_zstd and not _has_zstd_backend(),
                    "error": es.last_error,
                },
                "game_font": {
                    "loaded": gf.loaded,
                    "scale_pct": gf.scale_pct,
                    "modified": gf.modified,
                    "book_font_size_px": self.book_font_size_px,
                },
                "presets": {k: list(v) for k, v in GAME_PREVIEW_PRESETS.items()},
            }

    def get_nav_groups(self, tab: str) -> List[Dict[str, Any]]:
        with self.lock:
            groups: List[Dict[str, Any]] = []
            if tab == "story":
                grouped: Dict[str, List[StorySceneNode]] = {}
                titles: Dict[str, str] = {}
                for sc in self.project.story_scenes:
                    grouped.setdefault(sc.chapter_key, []).append(sc)
                    titles[sc.chapter_key] = sc.chapter_title
                for ckey, _, _ in CHAPTER_DEFS:
                    items = grouped.get(ckey)
                    if not items:
                        continue
                    out_items = []
                    done_cnt = 0
                    ai_cnt = 0
                    for sc in items:
                        desc = f" — {sc.description}" if sc.description else ""
                        lbl = f"{sc.func_name}{desc} [{sc.map_label}]"
                        dn = self.is_scope_done(sc.vpath, func_name=sc.func_name)
                        ai = (not dn) and self.has_scope_ai_edited(sc.vpath, func_name=sc.func_name)
                        if dn:
                            done_cnt += 1
                        elif ai:
                            ai_cnt += 1
                        out_items.append({"label": lbl, "title": lbl, "vpath": sc.vpath, "func_name": sc.func_name, "done": dn, "ai": ai})
                    g_done = bool(out_items) and done_cnt == len(out_items)
                    groups.append({
                        "id": ckey, "title": titles[ckey], "items": out_items,
                        "done_cnt": done_cnt, "ai_cnt": ai_cnt, "total_cnt": len(out_items),
                        "done": g_done, "has_ai": (not g_done) and ai_cnt > 0,
                    })
            elif tab == "npc":
                grouped_n: Dict[str, List[NpcDialogNode]] = {}
                ltitles: Dict[str, str] = {}
                order: List[str] = []
                for n in self.project.npc_dialogs:
                    if n.location_key not in grouped_n:
                        grouped_n[n.location_key] = []
                        ltitles[n.location_key] = n.location_title
                        order.append(n.location_key)
                    grouped_n[n.location_key].append(n)
                for lkey in order:
                    out_items = []
                    done_cnt = 0
                    ai_cnt = 0
                    for n in grouped_n[lkey]:
                        lbl = f"{n.npc_display} ({n.npc_func})"
                        dn = self.is_scope_done(n.vpath, func_name=n.npc_func)
                        ai = (not dn) and self.has_scope_ai_edited(n.vpath, func_name=n.npc_func)
                        if dn:
                            done_cnt += 1
                        elif ai:
                            ai_cnt += 1
                        out_items.append({"label": lbl, "title": f"{ltitles[lkey]} — {n.npc_display}", "vpath": n.vpath, "func_name": n.npc_func, "done": dn, "ai": ai})
                    g_done = bool(out_items) and done_cnt == len(out_items)
                    groups.append({
                        "id": lkey, "title": ltitles[lkey], "items": out_items,
                        "done_cnt": done_cnt, "ai_cnt": ai_cnt, "total_cnt": len(out_items),
                        "done": g_done, "has_ai": (not g_done) and ai_cnt > 0,
                    })
            elif tab == "books":
                books = self.project.build_books_index()
                by_cat: Dict[str, list] = {}
                for cat_lbl, bid, title, teid, pages in books:
                    by_cat.setdefault(cat_lbl, []).append((bid, title, teid, pages))
                for cat_lbl, items in by_cat.items():
                    out_items = []
                    done_cnt = 0
                    ai_cnt = 0
                    for bid, title, teid, pages in items:
                        eids = ([teid] if teid else []) + [peid for _, peid in pages]
                        eids_set = set(eids)
                        dn = self.is_scope_done("table_en/t_books.tbl", entry_ids=eids_set)
                        ai = (not dn) and self.has_scope_ai_edited("table_en/t_books.tbl", entry_ids=eids_set)
                        if dn:
                            done_cnt += 1
                        elif ai:
                            ai_cnt += 1
                        out_items.append({
                            "label": f"{title} ({len(pages)} стр.)", "title": title,
                            "vpath": "table_en/t_books.tbl", "entry_ids": eids,
                            "target_eid": pages[0][1] if pages else teid, "done": dn, "ai": ai,
                        })
                    g_done = bool(out_items) and done_cnt == len(out_items)
                    groups.append({
                        "id": cat_lbl, "title": cat_lbl, "items": out_items,
                        "done_cnt": done_cnt, "ai_cnt": ai_cnt, "total_cnt": len(out_items),
                        "done": g_done, "has_ai": (not g_done) and ai_cnt > 0,
                    })
            elif tab == "files":
                cat_order = [
                    "Сюжет и диалоги (scena)", "Таблицы игры (table_en)", "Интерфейс и настройки (YAML)",
                    "Бои и ИИ (ai / battle)", "Катсцены (cutscene)", "Мини-игры (minigame)", "Прочие скрипты (ani / др.)",
                ]
                grouped_f: Dict[str, List[ManagedFile]] = {}
                for vp in self.project.ordered_paths:
                    mf = self.project.files[vp]
                    grouped_f.setdefault(mf.category, []).append(mf)
                for cat in cat_order:
                    items = grouped_f.get(cat)
                    if not items:
                        continue
                    out_items = []
                    done_cnt = 0
                    ai_cnt = 0
                    for mf in items:
                        short = mf.virtual_path.split("/")[-1]
                        mc = mf.modified_count()
                        lbl = f"● {short} ({mc})" if mc else short
                        dn = self.is_scope_done(mf.virtual_path)
                        ai = (not dn) and self.has_scope_ai_edited(mf.virtual_path)
                        if dn:
                            done_cnt += 1
                        elif ai:
                            ai_cnt += 1
                        out_items.append({"label": lbl, "title": mf.virtual_path, "vpath": mf.virtual_path, "done": dn, "ai": ai})
                    g_done = bool(out_items) and done_cnt == len(out_items)
                    groups.append({
                        "id": cat, "title": cat, "items": out_items,
                        "done_cnt": done_cnt, "ai_cnt": ai_cnt, "total_cnt": len(out_items),
                        "done": g_done, "has_ai": (not g_done) and ai_cnt > 0,
                    })
            return groups


def _find_app_browser() -> Optional[str]:
    """Ищет Microsoft Edge или Google Chrome на Windows/macOS/Linux для запуска в режиме отдельного окна (--app)."""
    cands: List[str] = []
    if sys.platform == "win32":
        for env_k in ("PROGRAMFILES(X86)", "PROGRAMFILES", "LOCALAPPDATA"):
            base = os.environ.get(env_k, "")
            if base:
                cands.extend([
                    os.path.join(base, "Microsoft", "Edge", "Application", "msedge.exe"),
                    os.path.join(base, "Google", "Chrome", "Application", "chrome.exe"),
                ])
    else:
        for name in ("google-chrome", "chromium", "chromium-browser", "microsoft-edge"):
            found = shutil.which(name)
            if found:
                cands.append(found)
    for c in cands:
        if os.path.isfile(c):
            return c
    return None



def _is_book_context(preset_name: str = "", vpath: str = "") -> bool:
    lp = (preset_name or "").lower()
    lv = (vpath or "").lower()
    return ("книга" in lp) or ("газета" in lp) or ("t_books" in lv)


def _resolve_effective_box(
    game_font: GameFontManager,
    text: str,
    base_w: int,
    base_ml: int,
    preset_name: str = "",
    vpath: str = "",
    default_book_px: int = 20,
) -> Tuple[int, int, Optional[int]]:
    """Пересчитывает реальную вместимость окна игры с учётом тега <sNN>, шрифта книг по умолчанию и масштаба .fnt."""
    inline_px = extract_inline_font_size(text)
    if inline_px is None and default_book_px > 0 and _is_book_context(preset_name, vpath):
        inline_px = default_book_px
    inline_ratio = 1.0
    if inline_px is not None:
        base_px = PRESET_BASE_FONT_PX.get(preset_name, 26)
        inline_ratio = max(0.45, min(1.8, float(inline_px) / float(base_px)))
    eff_w = max(20, min(150, int(round(base_w / (game_font.horiz_scale_factor() * inline_ratio)))))
    eff_ml = max(1, min(70, int(round(base_ml / (game_font.vert_scale_factor() * inline_ratio)))))
    return eff_w, eff_ml, inline_px


_RU_SHORT_PREPS = {"в", "к", "с", "у", "о", "и", "а", "я", "не", "ни", "на", "по", "за", "из", "от", "до", "об", "во", "со", "ко", "но", "да", "же", "ли", "бы"}


def _justify_line_neat(words: List[str], target_w: int, indent: str = "") -> str:
    """Равномерно растягивает строку по ширине без уродливых дыр, сохраняя красную строку."""
    if not words:
        return ""
    raw = indent + " ".join(words)
    if len(words) < 3 or len(raw) >= target_w:
        return raw
    # Не растягиваем слишком короткие строки (< 62% ширины), чтобы не было «рек» пробелов
    if len(raw) < int(target_w * 0.62):
        return raw
    extra = target_w - len(raw)
    gaps = len(words) - 1
    # Ограничиваем максимум +2 доп. пробела на промежуток ради опрятности
    if extra > gaps * 2:
        return raw
    base_add, rem = divmod(extra, gaps)
    out = [indent + words[0]]
    for i in range(1, len(words)):
        sp = 1 + base_add + (1 if (i - 1) < rem else 0)
        out.append(" " * sp + words[i])
    return "".join(out)


def _wrap_paragraph_neat(text: str, width: int, first_indent: str = "", justify: bool = True) -> List[str]:
    """Переносит абзац по словам с защитой висячих однобуквенных предлогов и выравниванием по ширине."""
    words = [w for w in text.split() if w]
    if not words:
        return []
    lines_words: List[List[str]] = []
    cur: List[str] = []
    cur_len = len(first_indent)
    is_first = True
    for w in words:
        wlen = visible_len(w)
        if not cur:
            cur.append(w)
            cur_len = (len(first_indent) if is_first else 0) + wlen
        elif cur_len + 1 + wlen <= width:
            cur.append(w)
            cur_len += 1 + wlen
        else:
            # Защита от висячего предлога в конце строки (переносим его на следующую строку)
            if len(cur) >= 3 and cur[-1].lower().strip('""«»([') in _RU_SHORT_PREPS:
                moved = cur.pop()
                lines_words.append(cur)
                is_first = False
                cur = [moved, w]
                cur_len = visible_len(moved) + 1 + wlen
            else:
                lines_words.append(cur)
                is_first = False
                cur = [w]
                cur_len = wlen
    if cur:
        lines_words.append(cur)

    result: List[str] = []
    last_idx = len(lines_words) - 1
    for i, lw in enumerate(lines_words):
        ind = first_indent if i == 0 else ""
        if justify and i < last_idx:
            result.append(_justify_line_neat(lw, width, ind))
        else:
            result.append(ind + " ".join(lw))
    return result


def _split_semantic_paragraphs(text: str) -> List[str]:
    """Определяет смысловые абзацы в длинном сплошном русском тексте по маркерам смены темы."""
    if len(text) < 260:
        return [text]
    # Разбиваем на предложения, не разрывая сокращения и текст внутри кавычек
    sents: List[str] = []
    cur = []
    in_quotes = False
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch in ('"', '«', '»'):
            in_quotes = not in_quotes
        elif ch == "'" and (i == 0 or not text[i - 1].isalpha() or i + 1 == n or not text[i + 1].isalpha()):
            in_quotes = not in_quotes
        cur.append(ch)
        if not in_quotes and ch in ".!?" and i + 1 < n:
            j = i + 1
            while j < n and text[j] in '"\'»)]':
                cur.append(text[j])
                j += 1
            if j < n and text[j] == " ":
                k = j
                while k < n and text[k] == " ":
                    k += 1
                if k < n and re.match(r'[А-ЯЁA-Z"\'«-]', text[k]):
                    s_str = "".join(cur).strip()
                    # Не рвём на коротких сокращениях типа "г.", "т.д.", "др."
                    if not re.search(r"(?:^|\s)(?:г|в|т|д|п|с|н|э|ул|др|пр|см|им|тыс|млн|млрд)\.$", s_str, re.IGNORECASE):
                        sents.append(s_str)
                        cur = []
                        i = k
                        continue
        i += 1
    tail = "".join(cur).strip()
    if tail:
        sents.append(tail)

    if len(sents) < 4:
        return [text]

    topic_re = re.compile(
        r"^(?:"
        r"В ответ на|В свою очередь|В то же время|Тем временем|Между тем|"
        r"В связи с этим|По этой причине|В результате|В итоге|В заключение|"
        r"Кроме того|Более того|Однако|Тем не менее|Несмотря на|С другой стороны|"
        r"Вместе с тем|Впрочем|Наконец|В конечном|Соответственно|Таким образом|"
        r"Следовательно|Что касается|Что же касается|Кстати|К слову|"
        r"В середине|В начале|В конце|На следующий|Накануне|Ранее|Позже|Позднее|"
        r"После этого|Спустя|Недавно|Сегодня|Вчера|Завтра|"
        r"По словам|По мнению|По данным|Согласно|Как сообщается|Как стало известно|Как отмечают"
        r")\b",
        re.IGNORECASE,
    )

    paras: List[List[str]] = [[sents[0]]]
    for idx in range(1, len(sents)):
        s = sents[idx]
        prev_block = paras[-1]
        prev_chars = sum(len(x) for x in prev_block)
        rem_chars = sum(len(x) for x in sents[idx:])
        prev_ended_colon = prev_block[-1].rstrip().endswith(":")
        # Начинаем новый смысловой абзац только если:
        # - предыдущий абзац уже полноценный (>= 2 предложений или >= 160 симв.)
        # - оставшийся хвост не слишком крошечный (>= 90 симв.)
        # - предыдущее предложение не заканчивается двоеточием (перед цитатой)
        # - текущее предложение начинается со смыслового маркера смены темы/времени/реакции
        if (
            not prev_ended_colon
            and (len(prev_block) >= 2 or prev_chars >= 160)
            and rem_chars >= 90
            and topic_re.match(s)
        ):
            paras.append([s])
        else:
            paras[-1].append(s)

    return [" ".join(p) for p in paras]


def format_by_rules(text: str, max_width: int, max_lines: int) -> str:
    """
    Опрятная вёрстка текста по правилам русского языка с учётом ширины и высоты окна игры:
    - сохраняет ведущие игровые теги (<sNN>, <C..> и др.);
    - чистит типографику (безопасную для шрифта игры) и склеивает разорванные дефисные переносы;
    - корректно объединяет многострочные заголовки и разорванные предложения (никогда не рвёт заголовок пополам);
    - распознаёт оригинальные абзацы Falcom (\u3000), явные абзацы и смысловые абзацы в длинных текстах;
    - ставит красную строку (2 пробела) для новых абзацев в книгах/газетах, но НЕ ставит её для продолжения
      предложения с предыдущей страницы (со строчной буквы);
    - выравнивает основной текст по ширине без висячих предлогов и «рек» пробелов;
    - автоматически уплотняет межстрочные отбивки, если текст выходит за нижний край.
    """
    if not text.strip():
        return text

    prefix_tag, body = split_leading_font_tag(text)
    lead_extra = ""
    m_lead = re.match(r"^((?:<[A-Za-z][^>]*>)+)", body)
    if m_lead:
        lead_extra = m_lead.group(1)
        body = body[len(lead_extra):]
    full_prefix = prefix_tag + lead_extra

    # 1. Типографика (безопасная для font_0.fnt)
    body = smart_typograph(body)

    # 2. Превращаем оригинальный японский маркер абзаца Falcom (\u3000) в явный разрыв абзаца
    body = re.sub(r"[ \t]*\u3000+[ \t]*", "\n\n", body)

    # 3. Разбиение на сырые блоки с защитой от разрыва заголовков и предложений
    raw_lines = [ln.rstrip() for ln in body.replace("\r\n", "\n").replace("\r", "\n").split("\n")]
    max_raw_len = max((visible_len(ln.strip()) for ln in raw_lines), default=0)

    blocks: List[Tuple[str, str]] = []  # (kind: 'heading'|'list'|'body', text)
    buf: List[str] = []
    had_blank_sep = False
    in_heading = False
    heading_buf: List[str] = []

    def join_lines_clean(parts: List[str]) -> str:
        parts_j: List[str] = []
        for x in parts:
            xs = x.strip()
            if not xs:
                continue
            if parts_j and parts_j[-1].endswith("-") and not parts_j[-1].endswith(" -") and re.match(r"^[а-яёa-z]", xs):
                parts_j[-1] = parts_j[-1] + xs
            else:
                parts_j.append(xs)
        return re.sub(r" {2,}", " ", " ".join(parts_j)).strip()

    def flush_heading():
        nonlocal in_heading
        if heading_buf:
            h_txt = join_lines_clean(heading_buf)
            if h_txt:
                blocks.append(("heading", h_txt))
            heading_buf.clear()
        in_heading = False

    def flush_buf():
        if not buf:
            return
        joined = join_lines_clean(buf)
        if joined:
            blocks.append(("body", joined))
        buf.clear()

    def _ends_unfinished(s: str) -> bool:
        st = s.rstrip()
        if not st:
            return False
        if st[-1] in (",", ":", ";", "-", "—"):
            return True
        last_w = re.split(r"\s+", st)[-1].lower().strip('"\'«»()[]')
        return last_w in _RU_SHORT_PREPS

    for idx, ln in enumerate(raw_lines):
        stripped = ln.strip()
        if not stripped:
            # Если заголовок явно оборван (напр. заканчивается на "и" или следующая непустая строка со строчной) — не рвём его!
            next_nonempty = next((raw_lines[k].strip() for k in range(idx + 1, len(raw_lines)) if raw_lines[k].strip()), "")
            if in_heading and heading_buf and (
                _ends_unfinished(heading_buf[-1]) or bool(re.match(r"^[а-яёa-z]", next_nonempty))
            ):
                continue
            if buf and (
                _ends_unfinished(buf[-1]) or bool(re.match(r"^[а-яёa-z]", next_nonempty))
            ):
                continue
            flush_heading()
            flush_buf()
            had_blank_sep = True
            continue

        # Продолжение многострочного заголовка
        if in_heading:
            prev_h = heading_buf[-1]
            # Если строка начинается со строчной буквы ИЛИ предыдущая строка заголовка явно не закончена — это часть заголовка!
            if re.match(r"^[а-яёa-z]", stripped) or _ends_unfinished(prev_h):
                heading_buf.append(stripped)
                continue
            # Если предыдущая строка заголовка без точки и текущая короткая без точки и без отступа — тоже часть заголовка
            if (
                not prev_h.endswith((".", "!", "?"))
                and not ln.startswith("  ")
                and len(stripped) <= max_width // 2 + 12
                and not stripped.endswith((".", "!", "?"))
                and len(heading_buf) < 2
            ):
                heading_buf.append(stripped)
                continue
            flush_heading()

        # Новый заголовок/рубрика в начале или посреди страницы (напр. [Местный] ..., [Финансы] ..., ■ ...)
        m_rubric = re.match(r"^(\[[^\]]{2,30}\]\s+|■\s*|◆\s*|●\s*|★\s*|【)", stripped)
        if m_rubric:
            flush_buf()
            # Если после "[Рубрика] Заголовок." на той же строке сразу идёт абзац (после 2 пробелов или точки + Заглавной)
            m_split = re.match(r"^(\[[^\]]{2,30}\]\s+[^.!?]{5,90}?[.!?])(?:\s+)([А-ЯЁA-Z].*)$", stripped)
            if m_split:
                blocks.append(("heading", m_split.group(1).strip()))
                buf.append(m_split.group(2).strip())
                continue
            in_heading = True
            heading_buf.append(stripped)
            continue

        is_list_or_dialog = bool(re.match(r"^(?:[-—•*]\s+|\d+[.)]\s+)", stripped))
        if is_list_or_dialog:
            flush_buf()
            blocks.append(("list", stripped))
            continue

        # Если строка начинается со строчной буквы — она точно продолжает предыдущий буфер (или предыдущий блок!)
        if re.match(r"^[а-яёa-z]", stripped):
            if not buf and blocks:
                prev_k, prev_t = blocks[-1]
                blocks[-1] = (prev_k, join_lines_clean([prev_t, stripped]))
                continue
            buf.append(stripped)
            continue

        has_indent = ln.startswith("  ") or ln.startswith("\t")
        if has_indent and buf:
            flush_buf()

        # Естественный разрыв абзаца: предыдущая строка заметно короткая и закончена точкой/!/?, а текущая с заглавной
        if buf and max_raw_len >= 34:
            prev_s = buf[-1].strip()
            if (
                visible_len(prev_s) < int(max_raw_len * 0.68)
                and prev_s.endswith((".", "!", "?", '"'))
                and re.match(r'^[А-ЯЁA-Z"«]', stripped)
            ):
                flush_buf()

        buf.append(stripped)

    flush_heading()
    flush_buf()

    if not blocks:
        return text

    # 4. Автоматическое выделение смысловых абзацев внутри длинных сплошных блоков текста
    refined_blocks: List[Tuple[str, str]] = []
    for kind, content in blocks:
        if kind == "body":
            for sub_p in _split_semantic_paragraphs(content):
                refined_blocks.append(("body", sub_p))
        else:
            refined_blocks.append((kind, content))
    blocks = refined_blocks

    # 5. Красная строка (2 пробела) для книг/газет или многоабзацных текстов;
    # для продолжения предложения с предыдущей страницы (со строчной буквы) красную строку не ставим.
    body_count = sum(1 for k, _ in blocks if k == "body")
    use_indent = (max_lines >= 6) or (body_count >= 2)

    def render_blocks(use_blank_lines: bool) -> List[str]:
        out_lines: List[str] = []
        for bi, (kind, content) in enumerate(blocks):
            if bi > 0 and use_blank_lines:
                out_lines.append("")
            if kind == "heading":
                out_lines.extend(_wrap_paragraph_neat(content, max_width, first_indent="", justify=False))
            elif kind == "list":
                out_lines.extend(_wrap_paragraph_neat(content, max_width, first_indent="", justify=True))
            else:
                starts_lower = bool(re.match(r"^[а-яёa-z]", content))
                ind = "" if (not use_indent or (bi == 0 and starts_lower)) else "  "
                out_lines.extend(_wrap_paragraph_neat(content, max_width, first_indent=ind, justify=True))
        return out_lines

    has_heading = any(k == "heading" for k, _ in blocks)
    want_blanks = (had_blank_sep or has_heading or body_count >= 2) and len(blocks) > 1
    rendered = render_blocks(want_blanks)
    if want_blanks and len(rendered) > max_lines:
        rendered = render_blocks(False)

    return full_prefix + "\n".join(rendered)

def launch_web_ui(initial_path: Optional[str] = None, open_browser: bool = True, port: int = 0):
    from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
    from urllib.parse import urlparse, parse_qs

    state = EditorWebState(initial_path=initial_path)

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, format, *args):
            return  # Тихий лог

        def _send_json(self, obj: Any, status: int = 200) -> None:
            raw = json.dumps(obj, ensure_ascii=False).encode("utf-8")
            self.send_response(status)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)

        def _read_json(self) -> Dict[str, Any]:
            n = int(self.headers.get("Content-Length", "0") or 0)
            if n <= 0:
                return {}
            return json.loads(self.rfile.read(n).decode("utf-8"))

        def do_GET(self):
            u = urlparse(self.path)
            if u.path in ("/", "/index.html"):
                raw = _WEB_UI_HTML.encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(raw)))
                self.end_headers()
                self.wfile.write(raw)
                return
            try:
                if u.path == "/api/state":
                    self._send_json(state.get_state_dict())
                elif u.path == "/api/nav":
                    qs = parse_qs(u.query)
                    tab = (qs.get("tab") or ["story"])[0]
                    self._send_json({"groups": state.get_nav_groups(tab)})
                elif u.path == "/api/glossary":
                    with state.lock:
                        rules = [{"en_term": r.en_term, "correct_ru": r.correct_ru, "gender": r.gender, "wrong_variants": r.bad_variants()} for r in state.project.glossary.rules]
                    self._send_json({"rules": rules})
                else:
                    self._send_json({"error": "Not found"}, 404)
            except Exception as exc:
                self._send_json({"error": str(exc)}, 500)

        def do_POST(self):
            u = urlparse(self.path)
            try:
                body = self._read_json()
                p = state.project

                if u.path == "/api/open_mod":
                    pick = body.get("pick")
                    tpath = body.get("path", "")
                    if pick == "folder":
                        tpath = _native_pick_dialog("folder", "Выберите папку русификатора (Trails through Daybreak 2)")
                    elif pick == "file":
                        tpath = _native_pick_dialog("open_file", "Выберите RU_MOD.p3a или .yaml", [("P3A / YAML", "*.p3a *.yaml"), ("Все файлы", "*.*")])
                    if not tpath:
                        self._send_json({"opened": False})
                        return
                    self._send_json(state.open_mod(Path(tpath)))

                elif u.path == "/api/connect_en":
                    pick = body.get("pick")
                    tpath = body.get("path", "")
                    if pick == "folder":
                        tpath = _native_pick_dialog("folder", "Выберите папку установленной игры Steam")
                    elif pick == "file":
                        tpath = _native_pick_dialog("open_file", "Выберите оригинальный .p3a / .yaml", [("P3A / YAML", "*.p3a *.yaml"), ("Все файлы", "*.*")])
                    if not tpath:
                        self._send_json({"connected": False})
                        return
                    with state.lock:
                        n_p3a, n_yaml = p.connect_english_source(Path(tpath))
                        state.app_config["last_en_path"] = str(Path(tpath).resolve())
                        save_app_config(state.app_config)
                    self._send_json({"connected": True, "n_p3a": n_p3a, "n_yaml": n_yaml})

                elif u.path == "/api/entries":
                    vpath = body["vpath"]
                    func_filter = body.get("func_filter")
                    eids_filter = set(body["entry_ids"]) if body.get("entry_ids") else None
                    only_cyr = bool(body.get("only_cyr", True))
                    only_mod = bool(body.get("only_mod", False))
                    only_warn = bool(body.get("only_warn", False))
                    only_lat = bool(body.get("only_latin", False))
                    only_bm = bool(body.get("only_bm", False))
                    only_ai = bool(body.get("only_ai", False))
                    q = (body.get("query") or "").strip().lower()

                    with state.lock:
                        mf = p.ensure_loaded(vpath)
                        assert mf.entries is not None
                        if eids_filter is not None:
                            scope = [e for e in mf.entries if e.entry_id in eids_filter]
                        elif func_filter:
                            scope = [e for e in mf.entries if e.func_name == func_filter]
                        else:
                            scope = mf.entries

                        sp_map = state.get_speakers_for_file(vpath, mf)
                        rev_all = cyr_all = rev_cyr = 0
                        out = []
                        for idx, e in enumerate(scope, start=1):
                            is_c = has_cyrillic(e.original) or has_cyrillic(e.edited)
                            if e.reviewed:
                                rev_all += 1
                            if is_c:
                                cyr_all += 1
                                if e.reviewed:
                                    rev_cyr += 1
                            if only_cyr and not is_c and not e.is_modified:
                                continue
                            if only_mod and not e.is_modified:
                                continue
                            if only_bm and not e.bookmarked:
                                continue
                            if only_ai and not (e.ai_edited and not e.reviewed):
                                continue
                            if only_lat and not has_untranslated_latin(e.edited):
                                continue
                            _, gi = p.glossary.check_entry(e)
                            if only_warn and not (e.warning or gi):
                                continue
                            spk = sp_map.get(e.entry_id, "")
                            if q and (q not in e.original.lower() and q not in e.edited.lower() and q not in e.context.lower() and q not in e.english.lower() and q not in spk.lower()):
                                continue
                            out.append({
                                "idx": idx, "entry_id": e.entry_id, "context": e.context, "speaker": spk,
                                "english": e.english, "original": e.original, "edited": e.edited,
                                "reviewed": e.reviewed, "bookmarked": e.bookmarked, "ai_edited": (e.ai_edited and not e.reviewed),
                                "is_modified": e.is_modified, "warning": e.warning,
                                "gloss_issues_cnt": len(gi),
                            })

                        low_vp = vpath.lower()
                        preset_def = "Диалог (50×3)"
                        if "t_books" in low_vp or "t_archive" in low_vp or "t_tips" in low_vp:
                            preset_def = "Книга / Газета (52×16)"
                        elif any(k in low_vp for k in ("t_item", "t_skill", "t_shard", "t_hollowcore")):
                            preset_def = "Описание предмета (46×4)"

                    self._send_json({
                        "entries": out, "shown": len(out), "total": len(scope),
                        "pct_all": format_review_pct(rev_all, len(scope), False),
                        "pct_cyr": format_review_pct(rev_cyr, cyr_all, False),
                        "preset_default": preset_def,
                    })

                elif u.path in ("/api/entry/update", "/api/entry/preview"):
                    vpath = body["vpath"]
                    eid = body["entry_id"]
                    w = max(16, int(body.get("width", 50)))
                    ml = max(1, int(body.get("max_lines", 3)))
                    preset_name = str(body.get("preset", "") or "")
                    with state.lock:
                        mf = p.ensure_loaded(vpath)
                        assert mf.entries is not None
                        entry = next((e for e in mf.entries if e.entry_id == eid), None)
                        if entry is None:
                            self._send_json({"error": "Строка не найдена"}, 404)
                            return
                        if u.path == "/api/entry/update":
                            entry.edited = body.get("edited", "")
                            txt = entry.edited
                        else:
                            txt = body.get("text", entry.edited)
                        eff_w, eff_ml, inline_px = _resolve_effective_box(p.game_font, txt, w, ml, preset_name, vpath, state.book_font_size_px)
                        lines, over_x, over_y, max_line = analyze_game_overflow(txt, eff_w, eff_ml)
                        miss = "".join(p.game_font.missing_chars(txt)[:8])
                        rel, gi = p.glossary.check_entry(entry)
                        resp = {
                            "lines": lines, "over_x": over_x, "over_y": over_y, "max_line": max_line,
                            "eff_w": eff_w, "eff_ml": eff_ml, "inline_px": inline_px,
                            "font_scale_pct": p.game_font.scale_pct,
                            "byte_len": len(txt.encode("utf-8")), "missing_glyphs": miss,
                            "warning": entry.warning, "is_modified": entry.is_modified,
                            "gloss_issues": [m for _, m in gi[:3]],
                            "relevant_glossary": [{"en": r.en_term, "ru": r.correct_ru, "gender": r.gender} for r in rel[:8]],
                            "modified_count": p.total_modified_entries(),
                        }
                    self._send_json(resp)

                elif u.path == "/api/entry/format":
                    txt = body.get("text", "")
                    act = body.get("action", "")
                    w = max(16, int(body.get("width", 50)))
                    ml = max(1, int(body.get("max_lines", 3)))
                    preset_name = str(body.get("preset", "") or "")
                    vpath_fmt = str(body.get("vpath", "") or "")
                    with state.lock:
                        book_px = state.book_font_size_px
                        eff_w, eff_ml, _ = _resolve_effective_box(p.game_font, txt, w, ml, preset_name, vpath_fmt, book_px)
                    if act == "neat":
                        out_t = format_by_rules(txt, eff_w, eff_ml)
                    elif act == "justify":
                        out_t = align_text(txt, "justify", eff_w, eff_ml)
                    elif act == "left":
                        out_t = align_text(txt, "left", eff_w)
                    elif act == "center":
                        out_t = align_text(txt, "center", eff_w)
                    elif act == "right":
                        out_t = align_text(txt, "right", eff_w)
                    elif act == "indent_plus":
                        out_t = indent_text(txt, 2, False)
                    elif act == "indent_minus":
                        out_t = indent_text(txt, -2, False)
                    elif act == "first_indent":
                        out_t = indent_text(txt, 2, True)
                    elif act == "unwrap":
                        out_t = unwrap_paragraphs(txt)
                    elif act == "fit":
                        out_t = fit_text_to_box(txt, eff_w, eff_ml)
                    elif act == "typo":
                        out_t = smart_typograph(txt)
                    else:
                        out_t = txt
                    if book_px > 0 and _is_book_context(preset_name, vpath_fmt) and act in ("neat", "justify", "fit") and extract_inline_font_size(out_t) is None and len(out_t.strip()) > 60:
                        out_t = set_inline_font_size(out_t, book_px)
                    self._send_json({"text": out_t, "eff_w": eff_w, "eff_ml": eff_ml})

                elif u.path == "/api/review":
                    st_val = bool(body.get("state", True))
                    only_cyr = bool(body.get("only_cyr", False))
                    changed = 0
                    with state.lock:
                        if "scopes" in body:
                            for sc in body["scopes"]:
                                vp = sc["vpath"]
                                if vp not in p.files:
                                    continue
                                mf = p.ensure_loaded(vp)
                                fn = sc.get("func_name")
                                eids = set(sc["entry_ids"]) if sc.get("entry_ids") else None
                                for e in (mf.entries or []):
                                    if eids is not None and e.entry_id not in eids:
                                        continue
                                    if fn is not None and e.func_name != fn:
                                        continue
                                    if only_cyr and st_val and not (has_cyrillic(e.original) or has_cyrillic(e.edited)):
                                        continue
                                    if e.reviewed != st_val or (st_val and e.ai_edited):
                                        e.reviewed = st_val
                                        if st_val:
                                            e.ai_edited = False
                                        changed += 1
                        else:
                            vp = body["vpath"]
                            eids = set(body.get("entry_ids") or [])
                            mf = p.ensure_loaded(vp)
                            for e in (mf.entries or []):
                                if e.entry_id in eids and (e.reviewed != st_val or (st_val and e.ai_edited)):
                                    e.reviewed = st_val
                                    if st_val:
                                        e.ai_edited = False
                                    changed += 1
                        p.save_progress_state()
                    self._send_json({"ok": True, "changed": changed})

                elif u.path == "/api/ai_edited":
                    st_val = bool(body.get("state", True))
                    changed = 0
                    with state.lock:
                        if "scopes" in body:
                            for sc in body["scopes"]:
                                vp = sc["vpath"]
                                if vp not in p.files:
                                    continue
                                mf = p.ensure_loaded(vp)
                                fn = sc.get("func_name")
                                eids = set(sc["entry_ids"]) if sc.get("entry_ids") else None
                                for e in (mf.entries or []):
                                    if eids is not None and e.entry_id not in eids:
                                        continue
                                    if fn is not None and e.func_name != fn:
                                        continue
                                    if e.ai_edited != st_val:
                                        e.ai_edited = st_val
                                        if st_val:
                                            e.reviewed = False
                                        changed += 1
                        else:
                            vp = body["vpath"]
                            eids = set(body.get("entry_ids") or [])
                            mf = p.ensure_loaded(vp)
                            for e in (mf.entries or []):
                                if e.entry_id in eids and e.ai_edited != st_val:
                                    e.ai_edited = st_val
                                    if st_val:
                                        e.reviewed = False
                                    changed += 1
                        p.save_progress_state()
                    self._send_json({"ok": True, "changed": changed})

                elif u.path == "/api/bookmark":
                    vp = body["vpath"]
                    eids = set(body.get("entry_ids") or [])
                    st_val = bool(body.get("state", True))
                    with state.lock:
                        mf = p.ensure_loaded(vp)
                        for e in (mf.entries or []):
                            if e.entry_id in eids:
                                e.bookmarked = st_val
                        p.save_progress_state()
                    self._send_json({"ok": True})

                elif u.path == "/api/save_all":
                    with state.lock:
                        n_p3a, n_yaml = p.save_all()
                        p.save_progress_state()
                    self._send_json({"p3a_saved": n_p3a, "yaml_saved": n_yaml})

                elif u.path == "/api/export_mod":
                    dest = body.get("dest_dir", "")
                    if body.get("pick"):
                        dest = _native_pick_dialog("folder", "Выберите папку для копирования обновлённого русификатора")
                    if not dest:
                        self._send_json({"exported": False})
                        return
                    with state.lock:
                        files = p.export_mod_to_folder(Path(dest))
                    self._send_json({"exported": True, "files": files})

                elif u.path == "/api/launch_steam":
                    uri = "steam://rungameid/2668430"
                    if sys.platform == "win32":
                        os.startfile(uri)  # type: ignore[attr-defined]
                    else:
                        webbrowser.open(uri)
                    self._send_json({"ok": True})

                elif u.path == "/api/search_global":
                    q = body.get("query", "")
                    repl = body.get("replace_with", "")
                    do_apply = bool(body.get("apply", False))
                    cs = bool(body.get("case_sensitive", False))
                    rx = bool(body.get("regex", False))
                    ww = bool(body.get("whole_word", False))
                    in_en = bool(body.get("in_en", False))
                    flags = 0 if cs else re.IGNORECASE
                    pat_str = q if rx else re.escape(q)
                    if ww:
                        pat_str = r"\b" + pat_str + r"\b"
                    pat = re.compile(pat_str, flags)
                    hits = []
                    replaced = 0
                    with state.lock:
                        for vp in p.ordered_paths:
                            mf = p.ensure_loaded(vp)
                            for e in (mf.entries or []):
                                hay = e.english if in_en else e.edited
                                if pat.search(hay):
                                    if do_apply and not in_en:
                                        new_v = pat.sub(repl, e.edited)
                                        if new_v != e.edited:
                                            e.edited = new_v
                                            replaced += 1
                                    if len(hits) < 500:
                                        hits.append({"vpath": vp, "entry_id": e.entry_id, "context": e.context, "text": hay.replace("\n", " ↵ ")[:160]})
                    self._send_json({"hits": hits, "total": len(hits), "replaced": replaced})

                elif u.path == "/api/symbol_replace":
                    pairs = []
                    for chunk in (body.get("pairs_str") or "").split(";"):
                        if "=" in chunk:
                            a, b = chunk.split("=", 1)
                            if a.strip():
                                pairs.append((a.strip(), b.strip()))
                    with state.lock:
                        hits, ent, fls, _ = p.batch_replace_symbols(pairs, protect_tags=True, dry_run=bool(body.get("dry_run", True)))
                    self._send_json({"hits": hits, "entries": ent, "files": fls})

                elif u.path == "/api/glossary/add":
                    en_t = body.get("en_term", "").strip()
                    ru_t = body.get("correct_ru", "").strip()
                    g_val = str(body.get("gender") or "").strip().lower()
                    if g_val not in ("", "m", "f", "n"):
                        g_val = ""
                    wrong = [x.strip() for x in (body.get("wrong") or "").split(",") if x.strip()]
                    if not ru_t:
                        self._send_json({"error": "Укажите правильный RU перевод"}, 400)
                        return
                    with state.lock:
                        p.glossary.rules.append(GlossaryRule(en_term=en_t, correct_ru=ru_t, gender=g_val, bad_ru="; ".join(wrong)))
                        gpath = p.glossary.path or (Path(p.root_dir or Path.cwd()) / "daybreak2_glossary.json")
                        p.glossary.save_json(gpath)
                    self._send_json({"ok": True})

                elif u.path == "/api/glossary/update":
                    idx = int(body.get("index", -1))
                    g_val = str(body.get("gender") or "").strip().lower()
                    if g_val not in ("", "m", "f", "n"):
                        g_val = ""
                    with state.lock:
                        if 0 <= idx < len(p.glossary.rules):
                            p.glossary.rules[idx].gender = g_val
                            gpath = p.glossary.path or (Path(p.root_dir or Path.cwd()) / "daybreak2_glossary.json")
                            p.glossary.save_json(gpath)
                    self._send_json({"ok": True, "gender": g_val})

                elif u.path == "/api/glossary/delete":
                    idx = int(body.get("index", -1))
                    with state.lock:
                        if 0 <= idx < len(p.glossary.rules):
                            p.glossary.rules.pop(idx)
                            gpath = p.glossary.path or (Path(p.root_dir or Path.cwd()) / "daybreak2_glossary.json")
                            p.glossary.save_json(gpath)
                    self._send_json({"ok": True})

                elif u.path == "/api/glossary/autofill":
                    with state.lock:
                        t_name_vp = next((vp for vp in p.ordered_paths if vp.lower().endswith("t_name.tbl")), None)
                        added = 0
                        if t_name_vp:
                            mf_tn = p.ensure_loaded(t_name_vp)
                            added = p.glossary.seed_from_t_name(mf_tn.entries or [])
                            gpath = p.glossary.path or (Path(p.root_dir or Path.cwd()) / "daybreak2_glossary.json")
                            p.glossary.save_json(gpath)
                    self._send_json({"added": added})

                elif u.path == "/api/glossary/audit":
                    issues = []
                    with state.lock:
                        for vp in p.ordered_paths:
                            mf = p.ensure_loaded(vp)
                            for e in (mf.entries or []):
                                _, gi = p.glossary.check_entry(e)
                                for _, msg in gi:
                                    issues.append({"vpath": vp, "entry_id": e.entry_id, "context": e.context, "message": msg})
                                    if len(issues) >= 500:
                                        break
                            if len(issues) >= 500:
                                break
                    self._send_json({"issues": issues})

                elif u.path == "/api/game_font":
                    with state.lock:
                        if "book_font_size_px" in body:
                            raw_bpx = int(body.get("book_font_size_px", 20))
                            bpx = 0 if raw_bpx <= 0 else max(10, min(40, raw_bpx))
                            state.book_font_size_px = bpx
                            state.app_config["book_font_size_px"] = bpx
                            save_app_config(state.app_config)
                            if body.get("apply_books_all"):
                                ch, ck = p.batch_apply_inline_font_size("books", bpx if bpx > 0 else None)
                                self._send_json({"book_font_size_px": bpx, "changed": ch, "checked": ck})
                                return
                            self._send_json({"book_font_size_px": bpx})
                            return
                        if body.get("reflow_books"):
                            bpx = state.book_font_size_px if state.book_font_size_px > 0 else None
                            eff_w, _ = p.game_font.effective_preset("Книга / Газета (52×16)", bpx)
                            if bpx is not None:
                                p.batch_apply_inline_font_size("books", bpx)
                            ch, ck = p.batch_reflow_books(width=eff_w, justify=True)
                            self._send_json({"changed": ch, "checked": ck})
                            return
                        sc = max(70, min(130, int(body.get("scale_pct", 100))))
                        p.game_font.scale_pct = sc
                        p.game_font.modified = (sc != 100 or p.game_font.tracking_px != 0)
                        state.app_config["game_font_scale_pct"] = sc
                        save_app_config(state.app_config)
                    self._send_json({"scale_pct": p.game_font.scale_pct})

                elif u.path == "/api/io":
                    act = body.get("action", "")
                    vp = body.get("vpath")
                    if act in ("export_csv", "export_csv_all"):
                        out = _native_pick_dialog("save_file", "Экспорт в CSV", [("CSV", "*.csv")])
                        if not out:
                            self._send_json({})
                            return
                        with state.lock:
                            vpaths = p.ordered_paths if act == "export_csv_all" else ([vp] if vp else [])
                            n = p.export_csv(Path(out), vpaths)
                        self._send_json({"message": f"Экспортировано строк в CSV: {n}"})
                    elif act == "import_csv":
                        inp = _native_pick_dialog("open_file", "Импорт из CSV", [("CSV", "*.csv")])
                        if not inp:
                            self._send_json({})
                            return
                        with state.lock:
                            n = p.import_csv(Path(inp))
                            p.save_progress_state()
                        self._send_json({"message": f"Импортировано правок из CSV: {n}"})
                    elif act == "save_session":
                        out = _native_pick_dialog("save_file", "Сохранить сессию (.d2proj.json)", [("Сессия", "*.d2proj.json")])
                        if not out:
                            self._send_json({})
                            return
                        with state.lock:
                            n = p.save_session(Path(out))
                        self._send_json({"message": f"Сессия сохранена (правок: {n})"})
                    elif act == "load_session":
                        inp = _native_pick_dialog("open_file", "Загрузить сессию (.d2proj.json)", [("Сессия", "*.d2proj.json")])
                        if not inp:
                            self._send_json({})
                            return
                        with state.lock:
                            n = p.load_session(Path(inp))
                            p.save_progress_state()
                        self._send_json({"message": f"Сессия загружена (применено правок: {n})"})
                    else:
                        self._send_json({"error": "Неизвестное действие"}, 400)
                else:
                    self._send_json({"error": "Not found"}, 404)
            except Exception as exc:
                self._send_json({"error": str(exc)}, 500)

    server = ThreadingHTTPServer(("127.0.0.1", port), Handler)
    actual_port = server.server_address[1]
    url = f"http://127.0.0.1:{actual_port}/"
    if not open_browser:
        return server, url, state

    print(f"Daybreak 2 RU Editor запущен: {url}")
    print("Не закрывайте это окно консоли, пока работаете в редакторе (или нажмите Ctrl+C для выхода).")

    browser = _find_app_browser()
    if browser:
        try:
            subprocess.Popen([browser, f"--app={url}", "--window-size=1440,900"])
        except Exception:
            webbrowser.open(url)
    else:
        webbrowser.open(url)

    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        try:
            state.project.save_progress_state()
        except Exception:
            pass
        server.server_close()


def launch_gui(initial_path: Optional[str] = None) -> None:
    launch_web_ui(initial_path=initial_path)


if __name__ == "__main__":
    arg_path = sys.argv[1] if len(sys.argv) > 1 else None
    launch_web_ui(arg_path)