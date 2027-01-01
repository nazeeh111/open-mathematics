"""Cross-check the cases and deliberately corrupt witnesses and certificates."""
from itertools import product
import lzma

import moments
import openings
import trees
from openings import HERE, require


def rejected(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise ValueError("accepted a damaged specimen")


def damage():
    rejected(openings.read, "1,2 2,3", 4, 1)
    rejected(openings.read, "3,2", 4, 1)
    rejected(openings.read, "1,5", 4, 1)
    rejected(openings.read, "1,2", 4, 2)
    rejected(openings.packed, 4, [[(0, 1), (2, 3)]])
    rejected(openings.packed, 2, [[(0, 1)], [(0, 1)]], True)
    data = lzma.decompress((HERE / "ten.xz").read_bytes())
    code, count = trees.HEADER.unpack_from(data)
    first = data[trees.HEADER.size:trees.HEADER.size + count]
    rejected(trees.check_tree, code, first[:-1])
    rejected(trees.check_tree, code, first+b"\0")
    rejected(trees.check_tree, code, b"\0"+first[1:])  # all zeroes are already sorted
    rejected(trees.check_tree, code, b"\xff"+first[1:])
    rejected(trees.read_trees, b"")
    rejected(trees.read_trees, data[trees.HEADER.size+count:])
    print("Rejected invalid schedules and damaged trees")


def direct_cut(code):
    # Construct the successors by sorting the two old wire labels in each gate.
    order = list(range(10))
    layers = [tuple(zip(order[::2], order[1::2]))]
    for offset, jump in [(0, 1), (5, 2)]:
        keys = list(range(10))
        for i, label in enumerate(order):
            owner = i // 2
            shift = (i & 1) ^ ((code >> (owner + offset)) & 1)
            keys[label] = (owner + shift*jump) % 5
        order = sorted(range(10), key=keys.__getitem__)
        layers.append(tuple(zip(order[::2], order[1::2])))
    return layers


def physical_cases():
    """An independent census on ten ordered wires with fixed first layer."""
    wires = tuple(range(10))
    first = tuple(zip(wires[::2], wires[1::2]))
    sources = tuple(1 << (i//2) for i in wires)

    def rows(used, left=wires):
        if not left:
            yield ()
            return
        i = left[0]
        for k in range(1, len(left)):
            j = left[k]
            if used[i] & used[j]:
                continue
            for rest in rows(used, left[1:k]+left[k+1:]):
                yield ((i, j),) + rest

    all_rows = sum(1 for _ in rows((0,)*10))
    groups = {}
    sizes = {}
    for second in rows(sources):
        after = list(sources)
        for i, j in second:
            after[i] = after[j] = sources[i] | sources[j]
        count = 0
        for third in rows(after):
            count += 1
            order, code = openings.recognize([first, second, third])
            require(order == (1, 2), "unexpected topology")
            groups[code] = groups.get(code, 0) + 1
        sizes[count] = sizes.get(count, 0) + 1
    require(all_rows == 945 and sizes == {0: 160, 32: 384}, "matching counts")
    labels, _ = trees.cases()
    require(sorted(groups) == labels and sum(groups.values()) == 12288, "physical coverage")
    print("Fixed first layer,", all_rows, "second matchings,", sum(groups.values()),
          "full prefixes mapped onto", len(groups), "proof trees")


def case_audit():
    descriptions = {}
    full, _ = trees.cases()
    for code in range(1024):
        rows = direct_cut(code)
        order, least = openings.recognize(rows)
        require(order == (1, 2), "unrecognized prefix")
        descriptions.setdefault(least, []).append(code)
        if code == least:
            values = set()
            for test in product((0, 2, 3), repeat=5):
                word = sum(digit << (2*i) for i, digit in enumerate(test))
                for layer in rows[1:]:
                    for a, b in layer:
                        if (word >> a) & 1 and not (word >> b) & 1:
                            word ^= (1 << a) | (1 << b)
                values.add(word)
            require(sorted(values) == trees.cut(code), "cut mismatch")
    require(sorted(descriptions) == full, "different coverage")
    for least, members in descriptions.items():
        require(min(members) == least, "not the minimal representative")
    print("Checked all 1024 port assignments and", len(full), "cut images")


def recover():
    for code in range(1024):
        moments.check(10, direct_cut(code))
    for filename, n, depth in (("cycle6.txt", 6, 5), ("order124.txt", 18, 11),
                               ("order142.txt", 18, 11)):
        prefix = openings.read((HERE / filename).read_text(encoding="ascii"), n, depth)
        length = (n-2).bit_length()-1
        signs = moments.check(n, prefix[:length])
        del signs[0][next(iter(signs[0]))]
        rejected(moments.decode, n, length, signs)
    print("Reconstructed 1027 diagrams using pair signs")
