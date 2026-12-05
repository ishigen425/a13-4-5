"""Check an explicit 21-point block family, given as one decimal mask per line."""

import argparse
from collections import Counter
from pathlib import Path

from steiner21_certificate import masks, points


def verify_blocks(blocks, mode):
    if len(set(blocks)) != len(blocks):
        raise ValueError("the block family contains a duplicate")
    if any(not (0 < block < 1 << 21) or block.bit_count() != 5 for block in blocks):
        raise ValueError("every block must contain five distinct points in 0..20")
    coverage = Counter(face for block in blocks for face in masks(4, points(block)))
    if mode == "odd":
        if len(coverage) != 5985 or any(count % 2 == 0 for count in coverage.values()):
            raise ValueError("some four-set is covered an even number of times")
    else:
        if any(count != 1 for count in coverage.values()):
            raise ValueError("some four-set is covered more than once")
        if mode == "system" and len(coverage) != 5985:
            raise ValueError("some four-set is uncovered")
    return Counter(coverage.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("odd", "packing", "system"))
    parser.add_argument("file", type=Path)
    args = parser.parse_args()
    blocks = [int(line) for line in args.file.read_text().splitlines() if line.strip()]
    histogram = verify_blocks(blocks, args.mode)
    print(f"{args.mode}: {len(blocks)} verified blocks")
    for multiplicity, count in sorted(histogram.items()):
        print(f"{count} four-sets covered {multiplicity} time(s)")


if __name__ == "__main__":
    main()
