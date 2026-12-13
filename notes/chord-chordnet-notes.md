# Chord case study: the chordnet prover's notes (phase 3)

The workload `chordnet` (`examples/dsverify/chord/examples/chordnet/chordnet.go`), proved over the frozen
interface (tag `chord-interface-frozen`, `notes/chord-plain-plan.md` §7). Branch `chord-p3-chordnet`.

## State (2026-12-12)

`Node.wp_proof` is proved, with every chordnet function it calls and the two `crypto/sha1` functions
Perennial lacks; chordnet's `Link.wp_Node` and `chord_robust` rest only on go-chord's six cross-package
`sorry`s (`DefaultConfig`, `InitTCPTransport`, `Create`, `Join`, `Ring.Lookup`, `Ring.Leave`), which the
go-chord prover owns. No axiom, trusted code or `opaque` added; no frozen statement changed; no hub request.

## Internal specs (not frozen; one file each under `Chord/Spec/github_com/armon/go_chord/examples/chordnet/`)

- `WellFormed`: returns `decide d.WF` exactly (craqnet's proof: the size checks, then the `seen` map loop).
- `Config(d, i)`: `c ↦ cv` with `cv.Hostname' = d.nodes[i]` and `cfgOk cv` (the two stores touch only the
  stabilization interval).
- `VnodeId(host, idx)`: a new slice holding `chordId host (uint.nat idx)` (for every `idx`: `byte(idx >> 8)` and
  `W8 (idx / 256)` agree mod 256).
- `equalBytes(a, b)`: `decide (xs = ys)`, both slices read only at any fraction.
- `IsVnode(d, vn)`: `decide (isDeplVnode d ⟨id, vn.Host⟩)` exactly, from `p ↦□ vn ∗ vn.Id' ↦*□ id` (what
  `vnodePtr` gives). The first address equal to the host is the host, so the eight ids checked are its.
- `LookupOk(d, n, res)`: `true` on 1 to `n` pointers each `vnodePtr (isDeplVnode d)`: what `Ring.Lookup.spec`
  gives, so `Node`'s panic is unreachable.
- `digit`, `digits`: some string (`digits` by induction on a bound of `n`, through the recursive call).
- `ms(max)`: some `Duration`, for `max < 2^62` (`rand.Intn(max + 1)` needs a positive `int`).
- `join(d, i, t, create)`: from `d.WF`, `i < len`, `isTCP ok t` and `chordNet ok` (`ok = isDeplVnode d`): a ring
  `isRing ok r`. `Join`'s `chordAddr ok d.Nodes[j]` comes from `chordNet` at node `j`'s vnode 0
  (`ownVnodes_depl`); with one node and `create` false it loops forever, which the WP allows.
  Since H1 (2026-12-12) it also takes `threadBound GF ≤ 2 ^ 30` and the caller's `threadTok`, passed to
  `Create`/`Join` and returned.

`Node` (H1): the boot's `threadTok` (the crash bridge gives each generation's main thread one, with
`threadBound GF = threads`, and `chord_robust` takes `threads ≤ 2 ^ 30`) is kept in the rounds' invariant and
passed through `join`, `Ring.Lookup` and `Ring.Leave` (`wp_nodeProg` takes it and the bound).

`Node`'s rounds keep `∃ r, r_ptr ↦ r ∗ isRing ok r` (persistent `isRing`), the churn test's short-circuit
`&&` joined once (`wp_join (Q := fun w => ∃ b, ⌜w = #b⌝)`), so the lookup round is proved once.

## Library gaps (Perennial; proved here, Perennial unchanged)

- `crypto/sha1.New` (`Chord/Spec/crypto/sha1/New.lean`): a `hash.Hash` holding a `*digest` that has absorbed
  nothing (`Reset`, then the conversion; boring off).
- `(*crypto/sha1.digest).Sum(nil)` (`Chord/Spec/crypto/sha1/digest__Sum.lean`): a new slice holding
  `sha1 m`, the digest unchanged (a copy, `checkSum`, `append(nil, hash[:])`). Stated for `Sum(nil)` only.

Both belong in Perennial's `crypto/sha1` beside `Sum` and `digest.Write` (with `Sum` over any `in`, `ownSliceCap`
and `append`); `notes/perennial-changes.md` has the entry. Calls through the `hash.Hash` interface needed nothing
new: `wp_auto` resolves the method through `method_interface_ok`.

## Go bugs

None found in `chordnet.go`.
