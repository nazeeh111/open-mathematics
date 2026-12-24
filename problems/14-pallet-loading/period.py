"""Reduce the long side using the full-column phase theorem (coprime tile sides)."""

from dataclasses import dataclass
from math import gcd

from thin import floor_sum


def fitting_height(height: int, a: int, b: int) -> int:
    """Largest nonnegative combination of a and b at most height."""
    if height < 0 or min(a, b) <= 0:
        raise ValueError("requires nonnegative height and positive tile sides")
    if a>b:
        a,b = b,a
    if height<4*b:
        return height-min((height-i*b)%a for i in range(height//b+1))
    # The full range of residues contains some j*b with j<a.
    # Past this threshold height-j*b is a multiple of a above -a.
    if gcd(a, b) == 1:
        if height >= (a-1)*(b-1):
            return height
        # The least j with jb congruent to height modulo a gives a
        # direct certificate even below the Frobenius threshold.
        if (height*pow(b, -1, a) % a)*b <= height:
            return height
    count = height // a + 1
    total = floor_sum(count, b, -a, height)
    low, high = 0, b - 1
    while low < high:
        middle = (low + high) // 2
        qualifying = total - floor_sum(count, b, -a, height - middle - 1)
        if qualifying:
            high = middle
        else:
            low = middle + 1
    return height - low


@dataclass(frozen=True)
class WidthReduction:
    width: int
    height: int
    period: int
    removed_periods: int

    @property
    def tile_credit(self) -> int:
        return self.removed_periods * self.height


def reduce_width(width: int, height: int, a: int, b: int) -> WidthReduction:
    """Return a smaller core and tile credit with exactly the original optimum.

    The user of this function chooses the sweep axis. In the polynomial-height
    application height is the short side, after scaling by the tile-side gcd.
    """
    if min(width, height, a, b) <= 0 or gcd(a, b) != 1 or a == b:
        raise ValueError("requires positive dimensions and distinct coprime tile sides")
    height = fitting_height(height, a, b)
    period = a * b
    if not height:
        return WidthReduction(width, 0, period, 0)
    bands = height // min(a, b)
    reserves = height // period
    vacancies = height * (max(a, b) - 1)
    exchanges = bands * (bands - 1) // 2
    steps = (4 * reserves + 1) * exchanges + 4 * reserves
    threshold = vacancies + (vacancies + 1) * period * (steps + 1) + 1
    periods = 0 if width < threshold else (width - threshold) // period + 1
    return WidthReduction(width - periods * period, height, period, periods)
