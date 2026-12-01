#!/usr/bin/env python3
"""Verify every SHA256SUMS entry and reject unlisted payloads. Run before building."""
import argparse
import hashlib
from pathlib import Path, PurePosixPath
import re
import sys


def verify(root, checkout):
    listed = {}
    sums = root / 'SHA256SUMS'
    if sums.is_symlink():
        raise ValueError('manifest is a symbolic link')
    for i, line in enumerate(sums.read_text(encoding='utf-8').splitlines(), 1):
        m = re.fullmatch(r'([a-f0-9]{64})  (\S.*)', line)
        if m is None:
            raise ValueError(f'invalid manifest line {i}')
        digest, rel = m.groups()
        p = PurePosixPath(rel)
        if p.is_absolute() or '..' in p.parts or '.git' in p.parts or str(p) != rel or rel in listed or rel == 'SHA256SUMS':
            raise ValueError(f'invalid or duplicate path on line {i}: {rel}')
        listed[rel] = digest
    expected = set(listed) | {'SHA256SUMS'}
    dirs = {str(d) for f in expected for d in PurePosixPath(f).parents}
    todo = [root]
    actual = set()
    while todo:
        for p in todo.pop().iterdir():
            rel = p.relative_to(root).as_posix()
            if checkout and rel == '.git':
                continue
            if p.is_symlink():
                raise ValueError(f'symbolic link: {rel}')
            if p.is_dir() and rel in dirs:
                todo.append(p)
            elif p.is_file():
                actual.add(rel)
            else:
                raise ValueError(f'unlisted directory or special entry: {rel}')
    if actual != expected:
        raise ValueError(f'missing={sorted(expected-actual)}; extra={sorted(actual-expected)}')
    for rel, want in listed.items():
        if hashlib.sha256((root / rel).read_bytes()).hexdigest() != want:
            raise ValueError(f'hash mismatch: {rel}')
    print(f'{len(listed)} SHA-256 entries verified; {len(actual)} files including SHA256SUMS; no unlisted payloads')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checkout', action='store_true', help='ignore only the top-level .git metadata of a working checkout')
    args = parser.parse_args()
    try:
        verify(Path(__file__).resolve().parents[1], args.checkout)
    except (OSError, ValueError) as error:
        sys.exit(str(error))
