"""Generate the certificate up to the strict threshold for forcing 67."""
from pathlib import Path

from generate64 import BANDS, Band, generate_cover, select_rows


BAND = Band(61, BANDS[-1].m, 2**64, 2**66 + 67, 63)


def generate(filters):
    yield """import Segment
namespace Sieve
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
"""
    yield from generate_cover(BAND, filters, 66)
    yield "end Sieve\n"


if __name__ == "__main__":
    Path("Certificate66.lean").write_bytes(
        "\n".join(generate(select_rows(BAND))).encode("utf8"))
