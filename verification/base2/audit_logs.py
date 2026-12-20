"""Check saved run endpoints, CRT leaf counts and completion independently."""
from math import prod
from pathlib import Path

from plan import interval, plan, rows


HERE = Path(__file__).resolve().parent


def read(filename):
    return [dict(field.split("=", 1) for field in line.split())
            for line in (HERE / filename).read_text().splitlines()]


def require(fields, **expected):
    for key, value in expected.items():
        if fields.get(key) != str(value):
            raise ValueError(f"expected {key}={value} in {fields}")


def audit(bits, primary_name, independent_name):
    primary = read(primary_name)
    independent = read(independent_name)
    if len(primary) != 2 * len(bits) or len(independent) != len(bits):
        raise ValueError("wrong number of bands")
    for bit, header, result, check in zip(bits, primary[::2], primary[1::2], independent):
        first, stop, m = interval(bit)
        wheel = (2, 131, 139, 149, 163, 173) + ((179,) if bit >= 121 else ())
        if m % 131 == 0:
            wheel = tuple(p for p in wheel if p != 131) + (181,)
        rows_by_prime = rows(bit, first, m, 2000)
        leaves = prod(sum(rows_by_prime[p]) for p in wheel)
        stride = prod(wheel)
        max_words = leaves * ((stop - first + 64 * stride - 1) // (64 * stride))
        require(header, lower_exclusive=2**bit, upper_inclusive=2**(bit + 1),
                first=first, stop=stop, product=m, leaves=leaves, stride=stride,
                max_words=max_words, max_modulus=2000,
                wheel="".join(f"{p}," for p in wheel))
        require(result, visited=leaves, unresolved=0, complete=1)
        if not 0 < int(result["words"]) <= max_words:
            raise ValueError(f"invalid primary word count in band {bit}")

        _, _, stride, columns, _ = plan(bit, 0, 0, 2000)
        leaves = prod(map(len, columns))
        require(check, first=first, stop=stop, stride=stride, leaves=leaves,
                visited=leaves, unresolved=0)
        max_words = leaves * ((stop - first + 64 * stride - 1) // (64 * stride))
        if not 0 < int(check["words"]) <= max_words:
            raise ValueError(f"invalid independent word count in band {bit}")
        print(f"Band {bit} matched both logs and was complete.")


if __name__ == "__main__":
    audit(range(116, 121), "primary.txt", "independent.txt")
    audit(range(121, 128), "primary-128.txt", "independent-128.txt")
    audit(range(128, 129), "primary-129.txt", "independent-129.txt")
    audit(range(129, 130), "primary-130.txt", "independent-130.txt")
    audit(range(130, 131), "primary-131.txt", "independent-131.txt")
    audit(range(131, 132), "primary-132.txt", "independent-132.txt")
    audit(range(132, 133), "primary-133.txt", "independent-133.txt")
    audit(range(133, 134), "primary-134.txt", "independent-134.txt")
    audit(range(134, 135), "primary-135.txt", "independent-135.txt")
