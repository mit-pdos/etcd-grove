/- Lean-first (no Rocq counterpart).

**The server's rest-bucket invariant on the batch lock** (D11 (b) step (ii), slice 2; ledger 2026-12-11, "the
backend's batch lock", R-bk, amended 2026-12-12 at 52690ef39e: `restImg` at `restModelAt … k0`, the boot window's
`bootBkOk`). `srvPr γr k0 γls v`: the lock side's tracked view `v` (`backend.rbData P st.S`) is the image's rest part
of some committed prefix `A` of the server's log (`restImg`), and `|A|` is the half of the counter `γls` (link (a))
that the batch lock holds, the other half in the apply protocol's link.

`restImg` has two arms:
- the image's: every rest bucket but the auth ones as the rest model of `pre ++ A` from the start window `k0`
  (`restModelAt c0 boot k0`, the same form as `srvRestTB`'s at `k0`, `k0/2026-12-12`), with the lease records of
  `kvLeases` at some TTLs (`bkRestAtNALk`, `bkRestAtNAL`'s twin), and the auth buckets at the auth state after `A`;
- the first start's boot window, at `A = []`, at a start with nothing before it (`pre = []`) and stored index `0`
  (`c0 = 0`: the boot window's commits store `0`) only: each rest bucket absent, created and empty, or as its creator
  leaves it (`BootWin.bootBkOk`, the definition kveq-data's `dbCert` reads). A genuinely different fact from the
  image's (the rest buckets are still being created), kept as its own arm; at `c0 = 0` no identity row reaches past
  the empty prefix (`ILAgree.ilRows_first`), so the arm never has to transfer to a longer prefix (ledger 2026-12-12,
  "I-L finding 1", approved).

The parameter `k0` goes right after `γr` (the k0 lead's order). Defs tier: definitions and pure lemmas. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootWin
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModelM
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog
public import Perennial.Ghost.MonoNat

@[expose] public section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **`bkRestAtNAL` from the start window `k0`**: `D` holds every rest bucket but the auth ones as the rest model of
`L` from the in-memory members of the boot log's first `k0` entries (`restModelAt`), with the lease records of `T` at
some TTLs at least the table's requests, each the TTL a lessor of minimum `mt` gives (`leaseTTLsMt`). At
`k0 ≥ bootLog.length` it is `bkRestAtNAL` (`bkRestAtNALk_full`). -/
def bkRestAtNALk (mt : w64) (T : LeaseTable) (c0 : w64) (bootLog : List EntryM) (k0 : Nat) (L : List EntryModel)
    (D : backend.Data) : Prop :=
  ∃ f : w64 → w64, (leaseTTLsGeReq T f ∧ leaseTTLsMt mt T f) ∧ ∀ n ∈ restBuckets, ¬ auth.authBkts n →
    D.lookup n = (apply.restLeasesWith f T.ids (restModelAt c0 bootLog k0 L)).bk.lookup n

/-- At a start window holding the whole boot log, `bkRestAtNALk` is `bkRestAtNAL`. -/
theorem bkRestAtNALk_full {mt : w64} {T : LeaseTable} {c0 : w64} {b : List EntryM} {k0 : Nat}
    {L : List EntryModel} {D : backend.Data} (h : b.length ≤ k0) :
    bkRestAtNALk mt T c0 b k0 L D ↔ bkRestAtNAL mt T c0 b L D := by
  unfold bkRestAtNALk bkRestAtNAL
  rw [restModelAt_full c0 b k0 L h]

/-- **The boot window's rest view**: every rest bucket absent, created and empty, or as its creator leaves it. -/
def bootWinOk (v : GMap GoString backend.BktData) : Prop :=
  ∀ n ∈ restBuckets, bootBkOk n (v.lookup n)

/-- (I-L) **The image's rest part of the committed prefix `A`, or the first start's boot window** (at the empty
prefix, `pre = []` and stored index `0`; see the module docstring). -/
def restImg (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (v : GMap GoString backend.BktData) : Prop :=
  (bkRestAtNALk γr.kv.lt.mt (kvLeases γr.kv (γr.raft.pre ++ A)) γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A) v ∧
      authBucketsAt (srvImgModelOn γr A).2.2.2.2 v) ∨
    (A = [] ∧ γr.raft.pre = [] ∧ γr.kv.c0 = W64 0 ∧ bootWinOk v)

/-- `restImg` reads only the rest buckets: a write to any other bucket keeps it. -/
theorem restImg_congr {γr : ReadNames} {k0 : Nat} {A : List EntryModel} {v v' : GMap GoString backend.BktData}
    (h : ∀ n ∈ restBuckets, v'.lookup n = v.lookup n) (hv : restImg γr k0 A v) : restImg γr k0 A v' := by
  rcases hv with ⟨⟨f, hf, hD⟩, ha⟩ | ⟨hA, hpre, hc0, hb⟩
  · left
    refine ⟨⟨f, hf, fun n hn hna => (h n hn).trans (hD n hn hna)⟩, ?_⟩
    have hdo : authDataOf v' = authDataOf v := by
      unfold authDataOf
      rw [h go!"auth" (by decide), h go!"authUsers" (by decide),
        h go!"authRoles" (by decide)]
    unfold authBucketsAt at ha ⊢
    rw [hdo]; exact ha
  · right
    exact ⟨hA, hpre, hc0, fun n hn => (h n hn) ▸ hb n hn⟩

/-- A write to a bucket outside the rest buckets keeps `restImg`. -/
theorem restImg_insert_other {γr : ReadNames} {k0 : Nat} {A : List EntryModel}
    {v : GMap GoString backend.BktData} {m : GoString} (x : backend.BktData) (hm : m ∉ restBuckets)
    (hv : restImg γr k0 A v) : restImg γr k0 A (v.insert m x) := by
  refine restImg_congr (fun n hn => ?_) hv
  have hne : m ≠ n := fun e => hm (e ▸ hn)
  exact GMap.lookup_insert_ne v x hne

/-- The boot window's view is `restImg` at the empty prefix, at a start with nothing before it and stored index `0`. -/
theorem restImg_of_bootWin {γr : ReadNames} {k0 : Nat} {v : GMap GoString backend.BktData}
    (hpre : γr.raft.pre = []) (hc0 : γr.kv.c0 = W64 0) (h : bootWinOk v) : restImg γr k0 [] v :=
  Or.inr ⟨rfl, hpre, hc0, h⟩

/-- Before any bucket is created, the boot window holds. -/
theorem bootWinOk_empty : bootWinOk (∅ : GMap GoString backend.BktData) := by
  intro n _; left; exact GMap.lookup_empty n

/-- **A creator's write inside the boot window keeps it**: a rest bucket set to a value `bootBkOk` allows (created
empty, or as its creator leaves it). -/
theorem bootWinOk_insert {v : GMap GoString backend.BktData} {m : GoString} {x : backend.BktData}
    (h : bootWinOk v) (hx : bootBkOk m (some x)) : bootWinOk (v.insert m x) := by
  intro n hn
  by_cases e : m = n
  · subst e; rw [GMap.lookup_insert]; exact hx
  · rw [GMap.lookup_insert_ne v x e]; exact h n hn

/-- A created, empty bucket is allowed in the boot window. -/
theorem bootBkOk_created (n : GoString) : bootBkOk n (some ∅) := Or.inr (Or.inl rfl)

/-- A bucket as its creator leaves it is allowed in the boot window. -/
theorem bootBkOk_view (n : GoString) : bootBkOk n (bootRestView.lookup n) := Or.inr (Or.inr rfl)

end pure

noncomputable section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The server's `Pr`** (I-L's rest-bucket half; R-bk, G1 revised, amended 2026-12-12): the view `v` is
`restImg` of a committed prefix `A` of the server's log, whose length is the batch lock's half of the counter
`γls` (link (a); the other half in the apply protocol's link, raised at each of the apply thread's `Unlock`s). -/
def srvPr (γr : ReadNames) (k0 : Nat) (γls : GName) (v : GMap GoString backend.BktData) : IProp GF :=
  iprop(∃ A : List EntryModel, srvRLogLb γr.raft A ∗ monoNatAuthOwn γls (1 : Qp).half A.length ∗
    ⌜restImg γr k0 A v⌝)

end defs

end EtcdGrove
end Perennial
