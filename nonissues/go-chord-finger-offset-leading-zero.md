---
upstream: none
checked: 2026-12-11
links: []
blocks-proof: no
---

# fixFingerTable looks up a short key when a finger's offset starts with a zero byte

`powerOffset` returns `math/big`'s `Int.Bytes()`, the minimal big-endian bytes, so the offset
`id + 2^k mod 2^160` of a vnode is 19 bytes or fewer whenever its first byte is zero (about one finger
in 256). `fixFingerTable` looks that offset up as a key, and `between` compares it with 20-byte ids by
`bytes.Compare`, which orders bytes, not numbers: the short key sorts as if shifted left by a byte, and
the finger points at the successor of the wrong point on the ring.

**Why not an issue:** found by code reading while replacing `math/big` (notes/chord-plain-plan.md,
Q2); a finger only speeds up routing, so a wrong one costs hops, never a wrong answer. No test.

## Proof

no: the fork keeps the behaviour (its byte-array `powerOffset` returns the same bytes,
`TestPowerOffsetMatchesBig`), and lookup safety holds whatever the fingers point at.

## Notes

The fix is to return the offset at the id's width (`len(id)` bytes, leading zeros kept).
