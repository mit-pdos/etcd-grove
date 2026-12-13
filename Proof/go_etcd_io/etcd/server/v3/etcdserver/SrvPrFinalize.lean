/- Lean-first (no Rocq counterpart).

**`Finalize`'s bucket creations keep the server's `Pr`** (T3-open lead 4, task 4, 2026-12-13):
`bootstrappedCluster.Finalize.specPr` takes the caller's one-shot update `rbUpdS (Pr γB) (fun _ => True) r
(schema.withMemBkts r)` (`SetBackend`'s `MustCreateBackendBuckets` creates the membership buckets absent from the
tracked view, empty). At the server's `Pr := srvPr γr k0 γls` it holds outright (`srvPr_rbUpdS_memBkts`), with no
resource: `srvPr`'s view is `restImg` of a committed prefix `A`, and the creation keeps it at the same `A`
(`restImg_withMemBkts`). In the image's arm the membership buckets are present already (the rest model has them,
`restModel_isSome`), so the view does not change on the rest buckets; in the boot window's arm a bucket absent
becomes created and empty (`bootBkOk`'s second case).

Defs tier: definitions and lemmas. Its invariant is `srvPr`'s (`SrvPr.lean`). -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRecvFacts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestLeased
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBktsFresh
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RbUpdS

@[expose] public section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- The three membership buckets (`withMemBkts`'s). -/
private theorem memBkt_restBuckets {n : GoString}
    (h : n = go!"cluster" ∨ n = go!"members_removed" ∨ n = go!"members") :
    n ∈ restBuckets ∧ ¬ auth.authBkts n ∧ mvcc.leaseName ≠ n := by
  rcases h with rfl | rfl | rfl <;> refine ⟨by decide, ?_, by decide⟩ <;>
    simp [auth.authBkts] <;> decide

/-- **`restImg` survives the membership buckets' creation** (`schema.withMemBkts` of the view, the view kept
elsewhere): the same committed prefix `A`. -/
theorem restImg_withMemBkts {γr : ReadNames} {k0 : Nat} {A : List EntryModel}
    {r v0 v1 : GMap GoString backend.BktData}
    (h0 : ∀ n, v0.lookup n = r.lookup n) (h1 : ∀ n, v1.lookup n = (schema.withMemBkts r).lookup n)
    (hA : restImg γr k0 A v0) : restImg γr k0 A v1 := by
  -- off the membership buckets, the view is unchanged
  have hoff : ∀ n, ¬ (n = go!"cluster" ∨ n = go!"members_removed" ∨ n = go!"members") →
      v1.lookup n = v0.lookup n := by
    intro n hn
    rw [h1, schema.withMemBkts_lookup, if_neg hn, h0]
  -- on one present in the view, unchanged too
  have hpres : ∀ n, (n = go!"cluster" ∨ n = go!"members_removed" ∨ n = go!"members") →
      (v0.lookup n).isSome → v1.lookup n = v0.lookup n := by
    intro n hn hs
    rw [h1, schema.withMemBkts_lookup, if_pos hn, h0]
    rw [h0] at hs
    unfold backend.bktOf
    cases e : r.lookup n with
    | none => rw [e] at hs; simp at hs
    | some x => rfl
  rcases hA with ⟨⟨f, hf, hD⟩, ha⟩ | ⟨hA0, hpre, hc0, hb⟩
  · -- the image's arm: the rest model has the membership buckets
    refine restImg_congr (fun n _ => ?_) (Or.inl ⟨⟨f, hf, hD⟩, ha⟩)
    by_cases hn : n = go!"cluster" ∨ n = go!"members_removed" ∨ n = go!"members"
    · obtain ⟨hr, hna, hl⟩ := memBkt_restBuckets hn
      apply hpres n hn
      rw [hD n hr hna, restLeasesWith_lookup_other _ _ _ n hl, restModelAt_eq_take]
      apply restModel_isSome
      rcases hn with rfl | rfl | rfl <;> simp [restBoot, restBootBk]
    · exact hoff n hn
  · -- the boot window's arm: an absent bucket created empty
    refine Or.inr ⟨hA0, hpre, hc0, fun n hn => ?_⟩
    by_cases hm : n = go!"cluster" ∨ n = go!"members_removed" ∨ n = go!"members"
    · cases e : v0.lookup n with
      | some x => rw [hpres n hm (by rw [e]; rfl)]; exact hb n hn
      | none =>
        rw [h1, schema.withMemBkts_lookup, if_pos hm]
        unfold backend.bktOf
        rw [← h0, e]
        exact bootBkOk_created n
    · rw [hoff n hm]; exact hb n hn

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **`Finalize.specPr`'s update at the server's `Pr`**: the membership buckets' creation keeps `srvPr`, at the
same committed prefix and counter half (`restImg_withMemBkts`). -/
theorem srvPr_rbUpdS_memBkts (γr : ReadNames) (k0 : Nat) (γls : GName) (r : GMap GoString backend.BktData) :
    ⊢ backend.rbUpdS (GF := GF) (srvPr γr k0 γls) (fun _ => True) r (schema.withMemBkts r) := by
  iunfold backend.rbUpdS
  iintro %v0 %v1 %h0 %h1 %_ HP
  iunfold srvPr at HP
  icases HP with ⟨%A, Hlb, Hls, %hA⟩
  imodintro
  iunfold srvPr
  iexists A
  iframe Hlb Hls
  ipureintro
  exact restImg_withMemBkts (fun n => h0 n trivial) (fun n => h1 n trivial) hA

end defs

end EtcdGrove
end Perennial
