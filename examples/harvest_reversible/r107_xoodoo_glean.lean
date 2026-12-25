import glean.speak
open glean

/-!
  r107_xoodoo_glean.lean — Round 107 (Wave 80):
  Closed Reversible Zero-LUT Daemen et al. `Xoodoo-p[12]` (384-Bit NIST LWC Xoodyak Permutation!)
  - Exact 5-factor algebraic `theta^{-1} = (I+T)(I+T^2)(I+T^4)(I+T^8)(rol16)` (`T^{32}=0`)
  - Exact involutory `chi_3` nonlinear layer
  - Auto-Generated Bit-Exact 12-Round Inverse Permutation!
  `sizeof = 48 B` (`12 x u32`), `glean 0.8.1`!
-/

world r107_xoodoo_world closed where
  registers
    a[i < 12] : u32
    p[k]      : u32 lent
    q[k]      : u32 lent
    b[k]      : u32 lent
  shared
    rc[i < 16] : u32
  fns
    xd_rol(x, r) = (shll(x & 0xFFFFFFFF, r) ^ shrl(x & 0xFFFFFFFF, 32 - r)) & 0xFFFFFFFF
    xd_ror(x, r) = (shrl(x & 0xFFFFFFFF, r) ^ shll(x & 0xFFFFFFFF, 32 - r)) & 0xFFFFFFFF
    xd_e(x)      = xd_rol(x, 5) ^ xd_rol(x, 14)
    xd_t8(x)     = x ^ xd_rol(x, 8) ^ xd_rol(x, 16)
    xd_t4(x)     = x ^ xd_rol(x, 20) ^ xd_rol(x, 24)
    xd_lane(x)   = xd_t4(xd_t8(xd_rol(x, 16)))
    xd_t2(x, x2) = x ^ xd_rol(x2, 10) ^ xd_rol(x2, 28)
    xd_t1(u, u1) = u ^ xd_rol(u1, 5) ^ xd_rol(u1, 14)

law xoodoo_round(r) of r107_xoodoo_world {
  borrow p[4] {
    borrow q[4] {
      -- 1. theta forward: P[x] = a[x] ^ a[4+x] ^ a[8+x]
      p[0] ^= a[0] ^ a[4] ^ a[8]
      p[1] ^= a[1] ^ a[5] ^ a[9]
      p[2] ^= a[2] ^ a[6] ^ a[10]
      p[3] ^= a[3] ^ a[7] ^ a[11]
      a[0] ^= xd_e(p[3])
      a[4] ^= xd_e(p[3])
      a[8]  ^= xd_e(p[3])
      a[1] ^= xd_e(p[0])
      a[5] ^= xd_e(p[0])
      a[9]  ^= xd_e(p[0])
      a[2] ^= xd_e(p[1])
      a[6] ^= xd_e(p[1])
      a[10] ^= xd_e(p[1])
      a[3] ^= xd_e(p[2])
      a[7] ^= xd_e(p[2])
      a[11] ^= xd_e(p[2])
      -- Uncompute p[0..3] via exact (I+T)(I+T^2)(I+T^4)(I+T^8)(rol16) on Q = a0^a1^a2!
      q[0] ^= xd_lane(a[0] ^ a[4] ^ a[8])
      q[1] ^= xd_lane(a[1] ^ a[5] ^ a[9])
      q[2] ^= xd_lane(a[2] ^ a[6] ^ a[10])
      q[3] ^= xd_lane(a[3] ^ a[7] ^ a[11])
      p[0] ^= xd_t1(xd_t2(q[0], q[2]), xd_t2(q[3], q[1]))
      p[1] ^= xd_t1(xd_t2(q[1], q[3]), xd_t2(q[0], q[2]))
      p[2] ^= xd_t1(xd_t2(q[2], q[0]), xd_t2(q[1], q[3]))
      p[3] ^= xd_t1(xd_t2(q[3], q[1]), xd_t2(q[2], q[0]))
      q[0] ^= xd_lane(a[0] ^ a[4] ^ a[8])
      q[1] ^= xd_lane(a[1] ^ a[5] ^ a[9])
      q[2] ^= xd_lane(a[2] ^ a[6] ^ a[10])
      q[3] ^= xd_lane(a[3] ^ a[7] ^ a[11])

      -- 2. rho_west: A1 shift_x(+1), A2 rol(11)
      a[7] <-> a[6]
      a[6] <-> a[5]
      a[5] <-> a[4]
      p[0] ^= xd_rol(a[8],  11)
      a[8]  ^= xd_ror(p[0], 11)
      a[8]  <-> p[0]
      p[1] ^= xd_rol(a[9],  11)
      a[9]  ^= xd_ror(p[1], 11)
      a[9]  <-> p[1]
      p[2] ^= xd_rol(a[10], 11)
      a[10] ^= xd_ror(p[2], 11)
      a[10] <-> p[2]
      p[3] ^= xd_rol(a[11], 11)
      a[11] ^= xd_ror(p[3], 11)
      a[11] <-> p[3]

      -- 3. iota
      a[0] ^= rc[r & 15]

      -- 4. chi_3 (exact involution!)
      borrow b[3] {
        b[0] ^= a[0] ^ ((~a[4]) & a[8])
        b[1] ^= a[4] ^ ((~a[8]) & a[0])
        b[2] ^= a[8]  ^ ((~a[0]) & a[4])
        a[0] <-> b[0]
        a[4] <-> b[1]
        a[8]  <-> b[2]
        b[0] ^= a[0] ^ ((~a[4]) & a[8])
        b[1] ^= a[4] ^ ((~a[8]) & a[0])
        b[2] ^= a[8]  ^ ((~a[0]) & a[4])

        b[0] ^= a[1] ^ ((~a[5]) & a[9])
        b[1] ^= a[5] ^ ((~a[9]) & a[1])
        b[2] ^= a[9]  ^ ((~a[1]) & a[5])
        a[1] <-> b[0]
        a[5] <-> b[1]
        a[9]  <-> b[2]
        b[0] ^= a[1] ^ ((~a[5]) & a[9])
        b[1] ^= a[5] ^ ((~a[9]) & a[1])
        b[2] ^= a[9]  ^ ((~a[1]) & a[5])

        b[0] ^= a[2] ^ ((~a[6]) & a[10])
        b[1] ^= a[6] ^ ((~a[10]) & a[2])
        b[2] ^= a[10] ^ ((~a[2]) & a[6])
        a[2] <-> b[0]
        a[6] <-> b[1]
        a[10] <-> b[2]
        b[0] ^= a[2] ^ ((~a[6]) & a[10])
        b[1] ^= a[6] ^ ((~a[10]) & a[2])
        b[2] ^= a[10] ^ ((~a[2]) & a[6])

        b[0] ^= a[3] ^ ((~a[7]) & a[11])
        b[1] ^= a[7] ^ ((~a[11]) & a[3])
        b[2] ^= a[11] ^ ((~a[3]) & a[7])
        a[3] <-> b[0]
        a[7] <-> b[1]
        a[11] <-> b[2]
        b[0] ^= a[3] ^ ((~a[7]) & a[11])
        b[1] ^= a[7] ^ ((~a[11]) & a[3])
        b[2] ^= a[11] ^ ((~a[3]) & a[7])
      }

      -- 5. rho_east: A1 rol(1), A2 shift_x(+2) + rol(8)
      p[0] ^= xd_rol(a[4], 1)
      a[4] ^= xd_ror(p[0], 1)
      a[4] <-> p[0]
      p[1] ^= xd_rol(a[5], 1)
      a[5] ^= xd_ror(p[1], 1)
      a[5] <-> p[1]
      p[2] ^= xd_rol(a[6], 1)
      a[6] ^= xd_ror(p[2], 1)
      a[6] <-> p[2]
      p[3] ^= xd_rol(a[7], 1)
      a[7] ^= xd_ror(p[3], 1)
      a[7] <-> p[3]
      a[8] <-> a[10]
      a[9] <-> a[11]
      p[0] ^= xd_rol(a[8],  8)
      a[8]  ^= xd_ror(p[0], 8)
      a[8]  <-> p[0]
      p[1] ^= xd_rol(a[9],  8)
      a[9]  ^= xd_ror(p[1], 8)
      a[9]  <-> p[1]
      p[2] ^= xd_rol(a[10], 8)
      a[10] ^= xd_ror(p[2], 8)
      a[10] <-> p[2]
      p[3] ^= xd_rol(a[11], 8)
      a[11] ^= xd_ror(p[3], 8)
      a[11] <-> p[3]
    }
  }
}

def main : IO Unit := speak "" r107_xoodoo_world [
  xoodoo_round.c
]
