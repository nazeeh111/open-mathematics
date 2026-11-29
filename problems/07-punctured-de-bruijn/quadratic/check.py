"""Power-of-two balance check in a normal basis, where squaring rotates bits."""
def balanced_masks(n):
    # Store one truth table for each orbit of degree-one or degree-two monomials.
    tables = [bytearray(1 << n) for _ in range(1 + n // 2)]
    mask = (1 << n) - 1
    for x in range(1 << n):
        tables[0][x] = x.bit_count() % 2
        for k in range(1, len(tables)):
            rotate = ((x >> k) | (x << (n-k))) & mask
            products = x & rotate
            if 2*k == n:
                products &= (1 << k) - 1  # Each unordered pair occurs just once.
            tables[k][x] = products.bit_count() % 2
    columns = [int.from_bytes(t, "little") for t in tables]
    value = previous = 0
    result = []
    for i in range(1, 1 << len(tables)):
        selected = i ^ (i >> 1)
        value ^= columns[(selected ^ previous).bit_length()-1]
        if value.bit_count() == 1 << (n-1):
            result.append(selected)
        previous = selected
    return result


if __name__ == "__main__":
    for degree in (1, 2, 4, 8, 16):
        survivors = balanced_masks(degree)
        assert survivors == [1]
        print(f"n={degree}: only the parity of the normal-basis coordinates is balanced")
