"""Emit the rank-three templates with their tetrahedra, up to labeled-complex isomorphism."""

from capcompat_templates import library, normalize, with_axes


def with_cells(cells, joins):
    shape = with_axes(cells, joins)
    if shape is None:
        return None
    faces, strips, axes = shape
    # normalize applies one vertex bijection to every record. Tuple lengths
    # distinguish the interior edges from the tetrahedra under this bijection.
    return faces, strips, [*axes, *cells]


if __name__ == "__main__":
    generate = library["gen"]
    generate.__globals__["extract"] = with_cells
    shapes = generate()
    assert len(shapes) == 368
    representatives = sorted({normalize(*shape) for shape in shapes})
    assert len(representatives) == 65
    for faces, strips, simplices in representatives:
        axes = [s for s in simplices if len(s) == 2]
        cells = [s for s in simplices if len(s) == 4]
        assert len(axes) == 3 and len(axes) + len(cells) == len(simplices)
        print(len(faces), len(strips), len(cells),
              *(v for row in (*faces, *strips, *axes, *cells) for v in row))
