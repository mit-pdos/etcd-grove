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

/-- (I-L) A bucket whose `getD ∅` is empty (absent or created empty) is allowed in the boot window. -/
theorem bootBkOk_of_getD_empty (n : GoString) {o : Option backend.BktData} (h : o.getD ∅ = ∅) : bootBkOk n o := by
  cases o with
  | none => exact Or.inl rfl
  | some x => simp only [Option.getD_some] at h; subst h; exact Or.inr (Or.inl rfl)

/-- (I-L; codex-1, #92, on `3929dda3db3`) **The image arm's `alarm` bucket is created**: the rest model holds the
log's alarm set's (`restModelAt_alarm`; #89 piece E: until then the boot's, empty), at any start window. -/
theorem bkRestAtNALk_alarm {mt : w64} {T : LeaseTable} {c0 : w64}
    {bootLog : List EntryM} {k : Nat} {L : List EntryModel} {D : backend.Data}
    (h : bkRestAtNALk mt T c0 bootLog k L D) : (D.lookup go!"alarm").isSome = true := by
  obtain ⟨f, -, hf⟩ := h
  rw [hf _ (by decide) (by simp [auth.authBkts]),
      restLeasesWith_lookup_other _ _ _ _ (by decide), restModelAt_alarm]
  rfl

/-- (I-L) **The image arm's `lease` bucket is always present**: `restBootBk` creates it empty, and
`restLeasesWith` only puts records into it. -/
private theorem restLeasesWith_lease_isSome (f : w64 → w64) (ids : List w64) (r : apply.RestM)
    (h : (r.bk.lookup go!"lease").isSome = true) :
    ((apply.restLeasesWith f ids r).bk.lookup go!"lease").isSome = true := by
  unfold apply.restLeasesWith
  induction ids generalizing r with
  | nil => exact h
  | cons id ids ih =>
    rw [List.foldl_cons]
    apply ih
    unfold apply.restGrantT apply.RestM.putIn
    change (((r.bk.insert mvcc.leaseName _).lookup go!"lease").isSome = true)
    have hl : mvcc.leaseName = go!"lease" := rfl
    rw [hl, GMap.lookup_insert]
    rfl

theorem bkRestAtNALk_lease_isSome {mt : w64} {T : LeaseTable} {c0 : w64}
    {bootLog : List EntryM} {k : Nat} {L : List EntryModel} {D : backend.Data}
    (h : bkRestAtNALk mt T c0 bootLog k L D) : (D.lookup go!"lease").isSome = true := by
  obtain ⟨f, -, hf⟩ := h
  rw [hf _ (by decide) (by simp [auth.authBkts])]
  apply restLeasesWith_lease_isSome
  rw [restModelAt_keep _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  simp [restBoot, restBootBk]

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

/-- (I-L; D67 lead 17, codex-1's #92 7680836469) **A constructor's write before the auth revision is initialized keeps
`srvPr`**: when the pre-image `r`'s `auth` bucket has no revision key (a fresh file, before `NewAuthStore`'s
`commitRevision`), the selected buckets `S` cover `auth`, and every selected rest bucket of the post-image `r'` is
allowed in the boot window, the update keeps `srvPr` at the same prefix and counter half. The view agrees with `r` on
`auth`, so `restImg`'s image arm (whose `authBucketsAre` needs the revision key) is impossible: the view is in the boot
window, and so is the updated one (`S`'s buckets from `r'`, the others unchanged). -/
theorem srvPr_rbUpdS_bootWin (γr : ReadNames) (k0 : Nat) (γls : GName) (S : GoString → Prop)
    (r r' : GMap GoString backend.BktData) (hS : S go!"auth")
    (hauth : ((r.lookup go!"auth").getD ∅).lookup schema.authRevisionKey = none)
    (hwin : ∀ n ∈ restBuckets, S n → bootBkOk n (r'.lookup n)) :
    ⊢ backend.rbUpdS (GF := GF) (srvPr γr k0 γls) S r r' := by
  iunfold backend.rbUpdS
  iintro %v0 %v1 %h0 %h1 %hoff HP
  iunfold srvPr at HP
  icases HP with ⟨%A, Hlb, Hls, %hA⟩
  imodintro
  iunfold srvPr
  iexists A
  iframe Hlb Hls
  ipureintro
  rcases hA with ⟨-, ha⟩ | ⟨hA0, hpre, hc0, hb⟩
  · exfalso
    have h3 := ha.1.2.2.1
    simp only [authDataOf] at h3
    rw [h0 _ hS, hauth] at h3
    cases h3
  · refine Or.inr ⟨hA0, hpre, hc0, fun n hn => ?_⟩
    by_cases hs : S n
    · rw [h1 n hs]; exact hwin n hn hs
    · rw [hoff n hs]; exact hb n hn

/-- (I-L; G1, D67 lead 18) **`restoreAlarms`' creation of the `alarm` bucket keeps `srvPr`**: in the
image arm the bucket is already created (`bkRestAtNALk_alarm`), so the view does not change; in the boot window an
absent bucket is created empty (`bootBkOk_created`). -/
theorem srvPr_rbUpdS_alarm (γr : ReadNames) (k0 : Nat) (γls : GName) (S : GoString → Prop)
    (r : GMap GoString backend.BktData) (hS : S go!"alarm") :
    ⊢ backend.rbUpdS (GF := GF) (srvPr γr k0 γls) S r (r.insert go!"alarm" ((r.lookup go!"alarm").getD ∅)) := by
  iunfold backend.rbUpdS
  iintro %v0 %v1 %h0 %h1 %hoff HP
  iunfold srvPr at HP
  icases HP with ⟨%A, Hlb, Hls, %hA⟩
  imodintro
  iunfold srvPr
  iexists A
  iframe Hlb Hls
  ipureintro
  have hv1 : v1.lookup go!"alarm" = some ((v0.lookup go!"alarm").getD ∅) := by
    rw [h1 _ hS, GMap.lookup_insert, h0 _ hS]
  have hsame : ∀ n, v1.lookup n = v0.lookup n ∨ n = go!"alarm" := by
    intro n
    by_cases hn : n = go!"alarm"
    · exact Or.inr hn
    · by_cases hs : S n
      · left; rw [h1 n hs, h0 n hs, GMap.lookup_insert_ne _ _ (Ne.symm hn)]
      · exact Or.inl (hoff n hs)
  rcases hA with ⟨hk, ha⟩ | ⟨hA0, hpre, hc0, hb⟩
  · have hv0 : v1.lookup go!"alarm" = v0.lookup go!"alarm" := by
      have h := bkRestAtNALk_alarm hk
      rw [hv1]; cases e : v0.lookup go!"alarm" with
      | none => rw [e] at h; cases h
      | some b => rfl
    refine restImg_congr (fun n _ => ?_) (Or.inl ⟨hk, ha⟩)
    rcases hsame n with h | h
    · exact h
    · subst h; exact hv0
  · refine Or.inr ⟨hA0, hpre, hc0, fun n hn => ?_⟩
    rcases hsame n with h | h
    · rw [h]; exact hb n hn
    · subst h; rw [hv1]
      cases e : v0.lookup go!"alarm" with
      | none => exact bootBkOk_created _
      | some b => rw [Option.getD_some, ← e]; exact hb _ hn

/-- (I-L) **`NewLessor`'s creation of the `lease` bucket keeps `srvPr`** for any tracked view `r`:
in the image arm the `lease` bucket is already present (`bkRestAtNALk_lease_isSome`), so inserting
`(r.lookup go!"lease").getD ∅` leaves the view unchanged; in the boot window an absent bucket is
created empty (`bootBkOk_created`). -/
theorem srvPr_rbUpdS_lease (γr : ReadNames) (k0 : Nat) (γls : GName) (S : GoString → Prop)
    (r : GMap GoString backend.BktData) (hS : S go!"lease") :
    ⊢ backend.rbUpdS (GF := GF) (srvPr γr k0 γls) S r (r.insert go!"lease" ((r.lookup go!"lease").getD ∅)) := by
  iunfold backend.rbUpdS
  iintro %v0 %v1 %h0 %h1 %hoff HP
  iunfold srvPr at HP
  icases HP with ⟨%A, Hlb, Hls, %hA⟩
  imodintro
  iunfold srvPr
  iexists A
  iframe Hlb Hls
  ipureintro
  have hv1 : v1.lookup go!"lease" = some ((v0.lookup go!"lease").getD ∅) := by
    rw [h1 _ hS, GMap.lookup_insert, ← h0 _ hS]
  have hsame : ∀ n, v1.lookup n = v0.lookup n ∨ n = go!"lease" := by
    intro n
    by_cases hn : n = go!"lease"
    · exact Or.inr hn
    · by_cases hs : S n
      · left; rw [h1 n hs, h0 n hs, GMap.lookup_insert_ne _ _ (Ne.symm hn)]
      · exact Or.inl (hoff n hs)
  rcases hA with ⟨hk, ha⟩ | ⟨hA0, hpre, hc0, hb⟩
  · have hls := bkRestAtNALk_lease_isSome hk
    refine restImg_congr (fun n _ => ?_) (Or.inl ⟨hk, ha⟩)
    rcases hsame n with h | h
    · exact h
    · subst h
      rw [hv1]
      cases e : v0.lookup go!"lease" with
      | none => rw [e] at hls; simp at hls
      | some b => rfl
  · refine Or.inr ⟨hA0, hpre, hc0, fun n hn => ?_⟩
    rcases hsame n with h | h
    · rw [h]; exact hb n hn
    · subst h
      rw [hv1]
      cases e : v0.lookup go!"lease" with
      | none => exact bootBkOk_created go!"lease"
      | some b =>
        have hb' := hb go!"lease" (by decide)
        rw [e] at hb'
        exact hb'

end defs

end EtcdGrove
end Perennial
