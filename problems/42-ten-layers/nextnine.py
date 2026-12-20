"""Test the reduced 27-word choices in an independent nine-wire part."""
from balanced import EIGHT, TEST, audit_cover, combine, fits
from projections import require
import splitchoices

CASES = ("Next27",)
RIGHT = (
    {0, 128, 192, 224, 240, 256, 288, 384, 392, 416, 424, 448, 456, 458,
     480, 484, 488, 490, 492, 494, 496, 500, 504, 506, 508, 510, 511},
    {0, 128, 160, 192, 224, 240, 256, 384, 392, 416, 424, 448, 456, 458,
     480, 484, 488, 490, 492, 494, 496, 500, 504, 506, 508, 510, 511},
    {0, 128, 192, 224, 240, 256, 384, 388, 392, 396, 448, 452, 456, 460,
     462, 480, 484, 488, 492, 494, 496, 500, 504, 508, 509, 510, 511},
)


def instance(name):
    require(name == "Next27", "unknown factor test")
    return splitchoices.instance(17, [combine(8, EIGHT, X) for X in RIGHT])


def covered(images):
    extra = [t for t in images if len(t) == 27]
    require(len(extra) == 7 and len(RIGHT) == 3, "wrong number of choices")
    require(all(len(t) == 27 for t in RIGHT), "wrong product sizes")
    for t in extra[:4]:
        require(fits(9, TEST, t), "missing 22-word restriction")
    for t, source in zip(extra[4:], RIGHT, strict=True):
        require(fits(9, source, t), "missing 27-word restriction")
    print("All seven additional nine-wire sets checked.", flush=True)


def audit():
    splitchoices.controls()
    covered(audit_cover()[9])


if __name__ == "__main__":
    audit()
