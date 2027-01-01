"""Two-register FP4 prefix decode. Bin Huang (@benny108), assisted by Codex."""

def unpack(z):
    """Input has 8 packed 2-bit indices and a zero high half."""
    if not 0 <= z < 65536:
        raise ValueError("high 16 bits must be zero")
    # Byte selectors 0,2,1,2 from low to high. Last two input bytes are zero.
    z = (z & 255) | ((z & 0xff00) << 8)
    for shift,mask in ((4,0x0f0f0f0f),(2,0x33333333)):
        t = z << shift
        z = (z | t) & mask
    t = z << 2
    z = z | t
    t = z >> 1
    # One three-input table, selecting NAND at each nibble's low bit.
    z = (z & 0xeeeeeeee) | (~(z & t) & 0x11111111)
    return z

def reference(z):
    labels = (1,5,11,14)
    return sum(labels[(z >> (2*i)) & 3] << (4*i) for i in range(8))

if __name__ == "__main__":
    offsets=set()
    for z in range(65536):
        y=unpack(z)
        assert y==reference(z)
        for i in range(16):
            changed=y^unpack(z^(1<<i))
            while changed:
                j=(changed & -changed).bit_length()-1
                offsets.add(j-i)
                changed&=changed-1
    assert offsets==set(range(-1,15,2)) | set(range(0,17,2))
    print("All 65536 words correct. Essential displacements:",sorted(offsets))
