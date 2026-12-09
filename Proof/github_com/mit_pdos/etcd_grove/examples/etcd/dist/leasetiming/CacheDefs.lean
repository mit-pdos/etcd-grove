/-
Lean-first (no Rocq counterpart).

**The cache machine's resource, lease side** (etcd-grove#90 S5 stage C; `notes/lease-timing-scw-proof.md`, "The node
side"): what the cache machine's system `sys` (a `*cache`) owns between calls, as far as it is about leases and the
clock. Its KV side (R2's `own/k ∈ σ` disjunct, R1's pending writes) is **blocked: client KV updates unsatisfiable at
auth off/`.revocable` (#90)** and is not here.

- `deadlineOk a d X`: the deadline `d` (a `time.Time` with a monotonic reading) is, from the anchor reading `a` (the
  `t0` read: the boot's reading `(a.mono, a.τ)`, `startNano` `a.s`), no later on the clock than the clock can
  reach by real time `X` at its slowest rate: `a.τ + (d.ext + a.s − a.mono)/(1 − ρ) ≤ X`. Then a later reading
  `mono' < d.ext + a.s` at real time `τ'` has `τ' < X` (S3's pairwise drift between the anchor and that reading).
- `ownedRes γn Γ k L v d`: an owned entry's lease side (ledger 2026-12-09, "lease-timing's tie records that ownership
  keys were created; the cache's resource holds R2's element"): the revoke right of `L`'s grant (ordinal `0` at
  `.revocable`), R2's element `L ↪[γn.o] some (k, v)` (`NodeInv.lean`: the entry's key `k` and cached value `v`), and a
  promise `validUntil Γ L 0 X` with an anchor and `deadlineOk`. `validUntil`/`revokeTok` stay abstract.
- `entryRes γn Γ k e`: the entry `e` (a `*entry`) of key `k` owned, and `ownedRes` when its `owned` is set.
- `cacheRes γ Γ c`: the nodes' invariant at some `γn` (the node's share `ltNodeShare γ Γ` opened once), the cache `c`'s
  fields (read-only), its map owned, every entry's `entryRes`, and the client: a lease client of the cluster's endpoints
  (`leaseClientAtL … (fun _ => True)`), and the machine's client facts (`ltClient`, `NodeDefs.lean`: what the KV calls'
  `kvClientAt` comes from; ledger 2026-12-09, "the cache's specs take the clock tie and S3").

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ClientLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.NodeInv
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.NodeDefs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net client Clock
open etcd_dist etcd_dist.view
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section pure
variable [GooseExts]

/-- **The deadline `d` is covered by the promise `X` from the anchor `a`** (see the file header). -/
def deadlineOk (a : ClockAnchor) (d : time.Time) (X : Rat) : Prop :=
  d.hasMono = true ∧
    (a.τ : Rat) + ((sint.Z d.ext' + sint.Z a.s - sint.Z a.mono : Int) : Rat) / (1 - rho) ≤ X

/-- **A reading before the deadline is before the promise**: a reading `(mono, τ')` after the anchor (within the
drift bound from it) whose monotonic value is below the deadline's (`mono < d.ext + a.s`) is at a real time below
`X`. -/
theorem deadlineOk_reach {a : ClockAnchor} {d : time.Time} {X : Rat} {mono : w64} {τ' : Nat}
    (hd : deadlineOk a d X) (hdr : driftOk (a.mono, a.τ) (mono, τ'))
    (hm : sint.Z mono < sint.Z d.ext' + sint.Z a.s) : (τ' : Rat) < X := by
  obtain ⟨-, hX⟩ := hd
  unfold driftOk at hdr
  obtain ⟨h1, -⟩ := hdr
  simp only at h1
  have hx : ((sint.Z mono - sint.Z a.mono : Int) : Rat) <
      ((sint.Z d.ext' + sint.Z a.s - sint.Z a.mono : Int) : Rat) := by
    exact_mod_cast (by omega : sint.Z mono - sint.Z a.mono < sint.Z d.ext' + sint.Z a.s - sint.Z a.mono)
  unfold rho at h1 hX
  grind

/-- **A granted deadline is covered by the grant's promise** (`get`'s acquisition): the deadline `guaranteed(t0, ttl)`,
`ttl·777777000` ns past the anchor's reading on the clock, is reached by real time `τ0 + ttl·777777000/(1 − ρ)` at the
clock's slowest, before the promise `promiseUntil τ0 ttl = τ0 + ttl·10⁹/(1 + ρ)` (`0.777777 ≤ 0.9/1.1`). -/
theorem deadlineOk_grant {a : ClockAnchor} {d : time.Time} {ttl : w64} (hm : d.hasMono = true)
    (hd : sint.Z d.ext' + sint.Z a.s - sint.Z a.mono = sint.Z ttl * 777777000) (ht : 0 ≤ sint.Z ttl) :
    deadlineOk a d (etcd_dist.promiseUntil (a.τ : Rat) ttl) := by
  refine ⟨hm, ?_⟩
  rw [hd]
  unfold etcd_dist.promiseUntil rho
  have ht' : (0 : Rat) ≤ (sint.Z ttl : Rat) := by exact_mod_cast ht
  push_cast
  grind

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- An anchor reading kept by the cache (as the lessor's `anchorAt`, `lease/InvLessor.lean`): the reading (one of the
boot's, `Clock.bootReading`), a bound of the clock, real time reached at it, and `startNano`. -/
def cacheAnchor (a : ClockAnchor) : IProp GF :=
  iprop(machineClockLb a.mono ∗ realTimeLb a.τ ∗
    globalAddr _root_.Perennial.time.startNano ↦□ a.s ∗ Clock.bootReading (a.mono, a.τ))

instance cacheAnchor_persistent (a : ClockAnchor) : Persistent (cacheAnchor (GF := GF) a) := by
  unfold cacheAnchor; infer_instance

/-- **An owned entry's lease side** (see the file header). -/
def ownedRes (γn : LtNodeNames) (Γ : DistView) (k : GoString) (L : w64) (v : GoString) (d : time.Time) :
    IProp GF :=
  iprop(revokeTok Γ L 0 ∗ L ↪[γn.o] (some (k, v) : Option (GoString × GoString)) ∗
    ∃ (X : Rat) (a : ClockAnchor), validUntil Γ L 0 X ∗ cacheAnchor a ∗ ⌜deadlineOk a d X⌝)

/-- **The entry `e`, with its lease side when owned.** -/
def entryRes (γn : LtNodeNames) (Γ : DistView) (k : GoString) (e : Loc) : IProp GF :=
  iprop(∃ v : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.entry, e ↦ v ∗
    if v.owned' then ownedRes γn Γ k v.lease' v.val' v.deadline' else True)

/-- **`entryOf`'s result, with its entry's resource**: from `cache.entryOf.spec`'s post and the map's entries, the
entry of `key` (taken out) and the wand that puts it back (a new entry is not owned). -/
theorem entryOf_res (γn : LtNodeNames) (Γ : DistView) (mref : GoMap) (ents : GMap GoString Loc) (key : GoString)
    (e : Loc) :
    ((⌜ents !! key = some e⌝ ∗ mref ↦$ ents) ∨
      (⌜ents !! key = none⌝ ∗ mref ↦$ (<[key := e]> ents) ∗
        e ↦ (zero_val github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.entry))) ∗
      ([∗map] k ↦ e' ∈ ents, entryRes (GF := GF) γn Γ k e') ⊢
    ∃ ents' : GMap GoString Loc, mref ↦$ ents' ∗ entryRes γn Γ key e ∗
      (entryRes γn Γ key e -∗ [∗map] k ↦ e' ∈ ents', entryRes γn Γ k e') := by
  iintro ⟨(⟨%h, Hm⟩ | ⟨%h, Hm, He⟩), Hall⟩
  · icases (BigSepM.bigSepM_lookup_acc h).1 $$ Hall with ⟨He, Hback⟩
    iexists ents
    iframe Hm He Hback
  · iexists <[key := e]> ents
    iframe Hm
    isplitl [He]
    · unfold entryRes
      iexists _
      iframe He
      simp
      itrivial
    · iintro He
      iapply (BigSepM.bigSepM_insert h).2
      iframe He Hall

/-- **The cache machine's system `c`, lease side** (`tok sys`'s skeleton; see the file header). -/
def cacheRes [π : NetProtoGS] (γ : LtNames) (Γ : DistView) (c : Loc) : IProp GF :=
  iprop(∃ (γn : LtNodeNames) (cli mref : Loc) (ents : GMap GoString Loc) (lp : Loc) (eps : List GoString)
    (V : WEnv GF), inv ltNodeN (ltNodeBody γ γn Γ) ∗
    structFieldRef github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache go!"cli" c ↦□ cli ∗ structFieldRef github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache go!"ents" c ↦□ mref ∗
    mref ↦$ ents ∗ ([∗map] k ↦ e ∈ ents, entryRes γn Γ k e) ∗
    leaseClientAtL cli lp eps V Γ (fun _ => True) ∗ ltClient Γ eps V cli)

end defs

end leasetiming
end EtcdGrove
end Perennial
