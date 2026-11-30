"""Verify a finite quotient of G3 in which the all-involutions law fails."""

from first_residual_module import Group


def main():
    group = Group()

    def evaluate(word):
        value = 0
        for mark in word:
            value = group.right_marks[int(mark)][value]
        return value

    relation = evaluate("0101")
    kernel = {0}
    queue = [0]
    for x in queue:
        children = [
            left[right[x]] for left, right in zip(group.left_marks, group.right_marks)
        ]
        children.append(group.multiply(relation, x))
        for child in children:
            if child not in kernel:
                kernel.add(child)
                queue.append(child)
    assert len(kernel) == 16
    assert evaluate("01") not in kernel and evaluate("2") not in kernel
    assert evaluate("012" * 4) not in kernel and evaluate("012" * 8) in kernel
    print("Normal closure order: 16. Quotient order: 128.")
    print("The images of 01 and 2 are involutions; their product has order 8.")


if __name__ == "__main__":
    main()
