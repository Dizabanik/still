"""Independent, arbitrary-precision correctness models; never use a compiler twin as truth."""
MASK = (1 << 31) - 1


def oracle(name, args):
    rounds, seed = args[:2]
    if not 0 <= rounds <= 100_000_000 or not 0 <= seed <= 65535:
        raise ValueError("input exceeds the benchmark's proven arithmetic domain")
    if name == "stdlib_vec":
        if len(args) != 3 or args[2] not in (0, 1):
            raise ValueError("the vector benchmark takes a reserve flag (0 or 1)")
        total = sum((i + 1) * ((i * 17 + seed) & 65535) for i in range(rounds)) & MASK
        return f"{total} 0\n".encode()
    if name == "stdlib_vec_matrix":
        if len(args) != 5:
            raise ValueError("the vector matrix takes length, seed, reserve, kind and batch count")
        reserve, kind, batches = args[2:]
        if reserve not in (0, 1) or kind not in range(4) or not 1 <= batches <= 1_000_000:
            raise ValueError("invalid vector matrix configuration")
        if rounds * batches > 100_000_000:
            raise ValueError("the vector matrix allows up to 100 million elements across batches")

        def weight(value):
            if kind == 0:
                return value % 256
            if kind == 3:
                return value + 3 * (value ^ 43690) + 5 * ((value * 3) % 65536) + 7 * (65535 - value)
            return value  # The floating workload round-trips exact quarters.

        total = 0
        for offset in range(min(batches, 4)):
            repetitions = 1 + (batches - 1 - offset) // 4
            subtotal = sum((i + 1) * weight((i * 17 + seed + offset) % 65536) for i in range(rounds))
            total += repetitions * subtotal
        return f"{total & MASK} {rounds * batches}\n".encode()
    if name == "stdlib_sort":
        if len(args) != 4 or args[2] not in range(4) or args[3] not in (0, 1):
            raise ValueError("the sorting benchmark takes a pattern (0..3) and a stable flag")
        pattern = args[2]
        state = seed
        values = []
        for i in range(rounds):
            state = (state * 1103515245 + 12345) & MASK
            values.append([state, i, rounds - i, state % 8][pattern])
        acc = 0
        for value in sorted(values):
            acc = (acc * 31 + value) & MASK
        return f"{acc} {rounds}\n".encode()
    n = args[2] if len(args) == 3 else None
    if n is not None and not 1 <= n <= 4096:
        raise ValueError("active length must be 1..4096")
    if name == "runtime_mix":
        h = seed
        for r in range(rounds):
            h = ((h*31)^r)&MASK
        values = [h]
    elif name == "dynamic_gather":
        data = [(i*17+seed)&65535 for i in range(n)]
        state, acc = seed, 0
        for r in range(rounds):
            state=(state*1103515245+12345)&MASK
            index=state%n
            data[index]=(data[index]*3+r)&65535
            acc=(acc+data[index])&MASK
        values=[acc,state]
    elif name == "indexed_graph":
        edges=[(i*17+1)%n for i in range(n)]
        data=[(i+seed)&65535 for i in range(n)]
        cursor,acc=seed%n,0
        for r in range(rounds):
            cursor=edges[cursor]
            data[cursor]=(data[cursor]+acc+r)&65535
            acc=(acc*31+data[cursor])&MASK
        values=[acc,cursor]
    elif name == "overlap_views":
        if n < 2:
            raise ValueError("overlap requires at least two elements")
        data=[(i+seed)&65535 for i in range(n)]
        acc=0
        for r in range(rounds):
            i=r%(n-1)
            data[i+1]=(data[i]*3+data[i+1]+r)&65535
            acc=(acc+data[i+1])&MASK
        values=[acc,data[-1]]
    elif name == "matrix4":
        matrix=[[( (row*4+col)*7+seed)&15 for col in range(4)] for row in range(4)]
        vector=[(seed+i)&65535 for i in range(4)]
        acc=0
        for r in range(rounds):
            vector=[(sum(a*b for a,b in zip(row,vector))+r)&65535 for row in matrix]
            for v in vector:
                acc=(acc*31+v)&MASK
        values=[acc,vector[0],vector[3]]
    elif name == "ring_pipeline":
        # Closed form independent of ring scheduling; three affine transforms give 27*x+13.
        values=[(27*(rounds*seed+rounds*(rounds-1)//2)+13*rounds)&MASK]
    else:
        raise ValueError("unknown oracle: " + name)
    return (" ".join(map(str,values))+"\n").encode()


def semantics_oracle(workload, rounds, seed, parameter, instrumented):
    """Closed-form models independent of the result/enum/ring/method implementations."""
    total = rounds * seed + rounds * (rounds - 1) // 2
    first = (seed + parameter - 1) // parameter
    last = (seed + rounds - 1) // parameter
    failures = max(0, last - first + 1) if rounds else 0
    failure_sum = parameter * failures * (first + last) // 2
    if workload == 'typed_result':
        checksum = 17 * total + 14 * rounds - 16 * failure_sum - 14 * failures
        counted, allocations, peak, cloned, checks = failures, 0, 0, 0, 0
    elif workload == 'owned_enum':
        counted = rounds - failures
        checksum = 4 * total + 3 * counted
        allocations, peak, cloned, checks = 2 * counted, 16 * bool(counted), 8 * counted, 4 * counted
    elif workload == 'owned_channel':
        # FIFO position is weighted by a 97-element period; order matters.
        periods, rest = divmod(rounds, 97)
        weights = sum(j + 7 for j in range(97))
        offsets = sum(j * (j + 7) for j in range(97))
        checksum = (periods * (seed * weights + offsets)
                    + 97 * weights * periods * (periods - 1) // 2
                    + sum((seed + periods * 97 + j) * (j + 7) for j in range(rest)))
        slots = 1 << (parameter - 1).bit_length()
        counted, allocations = rounds, rounds + 1
        peak, cloned, checks = 32 * slots + 8 * min(parameter, rounds), 0, 4 * rounds
    elif workload == 'struct_methods':
        # Each increment contributes to every subsequent partial sum. Count
        # occurrences by residue rather than simulating the measured loop.
        counted, checksum = seed, rounds * seed
        for residue in range(parameter):
            occurrences = (rounds - 1 - residue) // parameter + 1 if residue < rounds else 0
            increment = (seed + residue) % parameter + 1
            counted += occurrences * increment
            checksum += increment * (occurrences * (rounds - residue)
                                     - parameter * occurrences * (occurrences - 1) // 2)
        allocations, peak, cloned, checks = 1, 8, 0, rounds + 2
    elif workload == 'interface_views':
        counted, checksum = 2 * seed, rounds * seed
        for lane in range(2):
            turns = (rounds + 1 - lane) // 2
            scale = 1 + ((seed + lane) % 2)
            for residue in range(min(turns, parameter)):
                occurrences = (turns - 1 - residue) // parameter + 1
                increment = ((seed + lane + 2 * residue) % parameter + 1) * scale
                counted += occurrences * increment
                checksum += increment * (occurrences * (turns - residue)
                                         - parameter * occurrences * (occurrences - 1) // 2)
        allocations, peak, cloned, checks = 2, 40, 0, 6
    else:
        raise ValueError(workload)
    return [checksum % 2**64, counted, allocations, allocations, 0, peak, cloned,
            checks if instrumented else 2**64 - 1]
