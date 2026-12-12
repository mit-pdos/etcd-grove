/- Lean-first (no Rocq counterpart).

**D10's key-value lemmas over the decoded image (`skelPB`, `dataOfR`), set aside by R1** (ledger 2026-12-12, "R1
(B1/B8 amendment)"): the born store and D10's payload are at the structural K1 view (`skelP`, `dataOf`,
`skel/DataStoreKB.lean`); these lemmas read the key-value state off the buckets (`skel/MapsR.lean`) and are retired
with `MapsR`/`KVImg` once E approves the deletion. Nothing imports this module.

Defs tier: pure lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MapsLawsR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.DataStoreKB

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI go_etcd_io.raft.v3
open Perennial.EtcdGrove.Skel.Model (Img MOk)

section pure
variable [GooseExts]
/-- **A backend holds one state** (I-B: what a boot reads back is a function of the bytes): `kvImgIn` is functional,
by `kvImgIn_det` (revision, compaction revision, live leases, claim), `kvImgIn_au_det` (the auth state, canonical) and
`mvcc.api.mvccImageOk_det` (the mvcc state, from the `Key` bucket). -/
theorem kvImgIn_eq {D : backend.Data} {k k' : KVImg} (h : kvImgIn D k) (h' : kvImgIn D k') : k = k' := by
  obtain ⟨hr, hc, hl, hcl⟩ := kvImgIn_det h h'
  have ha := kvImgIn_au_det h h'
  have hs : k.st = k'.st := by
    obtain ⟨-, ⟨L, u, hi, hst, -⟩, -⟩ := h
    obtain ⟨-, ⟨L', u', hi', hst', -⟩, -⟩ := h'
    rw [hst, hst']; exact (mvcc.api.mvccImageOk_det hi hi').2.2
  cases k; cases k'
  simp only at hr hc hl hcl ha hs
  subst hr hc hl hcl ha hs
  rfl

/-- **The state `kvOfData` reads is the one the data holds** (any `k` with `kvImgIn D k`, off the pre-`Create`
class). -/
theorem kvOfData_eq {D : backend.Data} {k : KVImg} (hp : ¬ bkPreImageU D) (h : kvImgIn D k) : kvOfData D = k :=
  kvImgIn_eq (kvOfData_in hp ⟨k, h⟩) h

/-- **(Risk 5) A backend at stored index 0 holding the start state is a boot stage in K1's terms** (D6's obligation
over the real image, `obligations.md` row D6): pre-`Create` or not. -/
theorem bootStage_dataOfR_of {Conf : Type} {confAt : List LogEntry → Conf} (confOf : backend.Data → Conf)
    {D : backend.Data} (hi : uint.nat (metaIdx D) = 0) (h : kvImgIn D kvStart) :
    Skel.Model.bootStage (skelPB Conf confAt) (dataOfR confOf D) := by
  refine ⟨hi, ?_⟩
  show (kvOfData D) = kvImgOf (srvAuthSt0, [[], []], []) (-1) (W64 0)
  by_cases hp : bkPreImageU D
  · exact kvOfData_pre hp
  · exact kvOfData_eq hp h

/-- With no state decoding from a backend, it holds the start state (`kvOfData`'s fallback). -/
theorem kvOfData_none {D : backend.Data} (h : ¬ ∃ k, kvImgIn D k) : kvOfData D = kvStart := by
  unfold kvOfData
  split <;> (try split) <;> first | rfl | exact absurd ‹∃ k, kvImgIn D k› h

/-- An auth bucket without the revision key decodes to no auth state. -/
theorem not_authBucketsAt_of_noRev {D : backend.Data} {st : auth.AuthState}
    (h : ((D.lookup go!"auth").getD ∅).lookup EtcdGrove.schema.authRevisionKey = none) : ¬ authBucketsAt st D := by
  intro ha
  have h3 := ha.1.2.2.1
  unfold authDataOf at h3
  rw [h] at h3
  cases h3

/-- **(ledger 2026-12-12, reader (1)) A backend in the first start's boot window holds the start state** (I-B, I-F):
with the auth store's revision committed, it decodes to `kvStart` (`kvImgIn_start`); before it, no state decodes
(`authBucketsAre` reads the revision key) and `kvOfData`'s fallback is `kvStart`. -/
theorem kvOfData_bootWin {D : backend.Data} (h : bootWin D) : kvOfData D = kvStart := by
  obtain ⟨-, hc, hs, hf, hb, hk⟩ := h
  have hmem : ∀ n, n ∈ mvcc.restBuckets → bootBkOk n (D.lookup n) := hb
  have hA := hmem go!"auth" (by decide)
  have hU := hmem go!"authUsers" (by decide)
  have hR := hmem go!"authRoles" (by decide)
  have hL := hmem go!"lease" (by decide)
  unfold bootBkOk at hA hU hR hL
  have eA : bootRestView.lookup go!"auth" = some authBoot := by
    simp [bootRestView, authBucketsAfter, GMap.lookup_insert_eq_iff]
  have eU : bootRestView.lookup go!"authUsers" = some ∅ := by
    simp [bootRestView, authBucketsAfter, GMap.lookup_insert_eq_iff]
  have eR : bootRestView.lookup go!"authRoles" = some ∅ := by
    simp [bootRestView, authBucketsAfter, GMap.lookup_insert_eq_iff]
  have eL : bootRestView.lookup go!"lease" = some ∅ := by
    simp [bootRestView, authBucketsAfter, restBootBk, GMap.lookup_insert_eq_iff]
  rw [eU] at hU; rw [eR] at hR; rw [eL] at hL; rw [eA] at hA
  have hU' : (D.lookup go!"authUsers").getD ∅ = ∅ := by rcases hU with h | h | h <;> rw [h] <;> rfl
  have hR' : (D.lookup go!"authRoles").getD ∅ = ∅ := by rcases hR with h | h | h <;> rw [h] <;> rfl
  rcases hA with hA | hA | hA
  · apply kvOfData_none
    rintro ⟨k, hkI⟩
    exact not_authBucketsAt_of_noRev (by rw [hA]; rfl) hkI.1.1
  · apply kvOfData_none
    rintro ⟨k, hkI⟩
    exact not_authBucketsAt_of_noRev (by rw [hA]; rfl) hkI.1.1
  · have ha : authBucketsAt srvAuthSt0 D := by
      have e : authDataOf D = authDataOf (authBucketsAfter (∅ : GMap GoString backend.BktData)) := by
        unfold authDataOf
        rw [hA, hU', hR']
        simp [authBucketsAfter, GMap.lookup_insert_eq_iff]
      have h0 := authBucketsAt_after (∅ : GMap GoString backend.BktData)
      unfold authBucketsAt at h0 ⊢
      rw [e]; exact h0
    have hk' : ∀ k, backend.dget D mvcc.keyName k = none := by
      intro k; unfold backend.dget; rcases hk with h | h <;> rw [h] <;> rfl
    have hl : ∀ i, backend.dget D mvcc.leaseName (apply.leaseKey i) = none := by
      intro i; unfold backend.dget
      have hn : mvcc.leaseName = go!"lease" := rfl
      rw [hn]; rcases hL with h | h | h <;> rw [h] <;> rfl
    have hI := kvImgIn_start ha hk' hs hf hl hc
    by_cases hp : bkPreImageU D
    · exact kvOfData_pre hp
    · exact kvOfData_eq hp hI

/-- **The image law's key-value half over the real image** (I-B; D10's certificate): a backend off the pre-`Create`
class that holds the server's fold of `A` (`bkImg_kvImgIn_fold`) is ≈ K1's image of `A`, at the server's start
(`c0 = 0`, the alarm chain, the empty log: `MemberBoot.lean:80`) and entries at positive indices. -/
theorem dataOfR_kvEq_img {Conf : Type} {confAt : List LogEntry → Conf} (confOf : backend.Data → Conf)
    (γk : KVNames) (hc0 : γk.c0 = W64 0) (hch : γk.ch0 = apply.alarmChain true false false)
    (hlog : γk.log0 = [[], []]) (A : List EntryModel) (hA : ∀ m ∈ A, 0 < uint.Z m.index) {D : backend.Data}
    (hp : ¬ bkPreImageU D) (h : kvImgIn D (kvImgOf (kvFold γk A) (crevOf γk A) (kvClaim γk A))) :
    (skelPB Conf confAt).kvEq (dataOfR confOf D).kv
      (Skel.Model.img (skelPB Conf confAt) (A.map EntryModel.toLE)) := by
  have e := img_kvFold γk hc0 Conf Perennial.EtcdGrove.Robust.WalMeta confAt A hA
  rw [hch, hlog] at e
  show kvOfData D = _
  rw [kvOfData_eq hp h]
  exact e.symm

/-- **The image law over the real image** (I-B; D10): with the stored index `ci` and the committed log `C` whose first
`ci` entries are `A`'s, and the ConfState's clause, `Img C (dataOfR D)`. -/
theorem Img_dataOfR_of {Conf : Type} {confAt : List LogEntry → Conf} (confOf : backend.Data → Conf)
    (γk : KVNames) (hc0 : γk.c0 = W64 0) (hch : γk.ch0 = apply.alarmChain true false false)
    (hlog : γk.log0 = [[], []]) (A : List EntryModel) (hA : ∀ m ∈ A, 0 < uint.Z m.index) {D : backend.Data}
    (C : List LogEntry) (hci : uint.nat (metaIdx D) ≤ C.length)
    (htake : C.take (uint.nat (metaIdx D)) = A.map EntryModel.toLE)
    (hconf : 0 < uint.nat (metaIdx D) → confOf D = confAt (C.take (uint.nat (metaIdx D))) ∨
      (uint.nat (metaIdx D) < C.length ∧ confOf D = confAt (C.take (uint.nat (metaIdx D) + 1))))
    (hp : ¬ bkPreImageU D) (h : kvImgIn D (kvImgOf (kvFold γk A) (crevOf γk A) (kvClaim γk A))) :
    Img (skelPB Conf confAt) C (dataOfR confOf D) := by
  refine ⟨hci, ?_, hconf⟩
  exact (congrArg (fun L : List LogEntry =>
      (skelPB Conf confAt).kvEq (dataOfR confOf D).kv (Skel.Model.img (skelPB Conf confAt) L)) htake).mpr
    (dataOfR_kvEq_img confOf γk hc0 hch hlog A hA hp h)

/-- **A received image is an image of the committed log it certifies** (I-S, I-B; D10): at the log `A` the
certificate names (`srvImageOn_kvImgIn`), in the first class (`noAdminAbove`, S-AU) and with the ConfState's clause,
`Img (A.map toLE) (dataOfR D)`; the stored index is `|A|`. -/
theorem Img_of_imageOn {Conf : Type} {confAt : List LogEntry → Conf} (confOf : backend.Data → Conf)
    (γk : KVNames) (hc0 : γk.c0 = W64 0) (hch : γk.ch0 = apply.alarmChain true false false)
    (hlog : γk.log0 = [[], []]) (A : List EntryModel) (hA : srvIdxOkW (W64 0) A) {D : backend.Data} {i : w64}
    (hi : uint.Z i = uint.Z (W64 0) + A.length)
    (hci : backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta i)
    (hk : kvImgIn D (kvImgOf (kvFold γk A) (crevOf γk A) (kvClaim γk A)))
    (hconf : 0 < A.length → confOf D = confAt (A.map EntryModel.toLE)) :
    uint.nat (metaIdx D) = A.length ∧ Img (skelPB Conf confAt) (A.map EntryModel.toLE) (dataOfR confOf D) := by
  have hm : metaIdx D = i := metaIdx_encMeta hci
  have hn : uint.nat (metaIdx D) = A.length := by
    rw [hm]; have : uint.Z (W64 0) = 0 := rfl; word
  have hpos : ∀ m ∈ A, 0 < uint.Z m.index := by
    intro m hmA
    obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.mp hmA
    have := (hA n m hn').1
    have : uint.Z (W64 0) = 0 := rfl
    omega
  refine ⟨hn, ?_⟩
  by_cases hp : bkPreImageU D
  · -- only at `i = 0`, `A = []`: the start state
    have hA0 : A = [] := by
      by_cases h0 : i = W64 0
      · subst h0
        have : A.length = 0 := by have : uint.Z (W64 0) = 0 := rfl; omega
        exact List.eq_nil_of_length_eq_zero this
      · exfalso
        have : encMeta i = some (u64Be i) := by unfold encMeta; exact if_neg h0
        exact not_pre_of_ci (hci.trans this) hp
    subst hA0
    refine ⟨by simp [dataOfR, hn], ?_, by simp [dataOfR, hn]⟩
    show kvOfData D = _
    rw [kvOfData_pre hp]
    erw [List.map_nil, List.take_nil]
    rfl
  · have ht : List.take A.length (List.map EntryModel.toLE A) = List.map EntryModel.toLE A :=
      List.take_of_length_le (by simp)
    refine Img_dataOfR_of confOf γk hc0 hch hlog A hpos (A.map EntryModel.toLE) (by simp [hn]) (by rw [hn]; exact ht)
      (fun h => .inl (by rw [hn, ht]; exact hconf (by rw [hn] at h; exact h)))
      hp hk

/-- **The I-S tie of the provenance** (ledger 2026-12-11, route (i), 7eba5dbb8d; amendments 3, 417e3883d6, and 5,
ebc08f33148): K1's `WDOk` over `αd = dataAOfR confOf` reads the facade's own `d.prov`, so when `d.prov = some j` the
WAL's durable commit is at least `j` and the WAL has a synced record if `j > 0` (what C12's `catchUpWithBackend`,
`bootstrap.go:782-842`, needs of a renamed image; the backend's index tied to `j` is read off its own certificate,
`dsRt`'s `r = some (metaIdx D)`). -/
theorem prov_dataAOfR {Conf : Type} {confAt : List LogEntry → Conf} (confOf : backend.Data → Conf)
    {w : Skel.Model.WalAbsG (skelPB Conf confAt).Md (Skel.Model.RS (skelPB Conf confAt))} {d : DA} {j : Nat}
    (h : Skel.Model.WDOk w (dataAOfR (confAt := confAt) confOf d)) (hp : d.prov = some j) :
    Skel.Model.walDurCommitGe w j ∧ (0 < j → Skel.Model.walSyncedPos w) :=
  h.2 j (by simpa using hp)

end pure

section imgS
open Iris Iris.BI
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable {Conf : Type} {confAt : List LogEntry → Conf} (confOf : backend.Data → Conf)

/-- **The I-S side of D10: a received image's certificate gives K1's facts** (`fileOldG`'s `□ img i D` at the
network's certificate `srvImageOn γ`): a committed lower bound `A` of the cluster's log (`skelClb`), the image's
stored index `|A|`, and, in the first class and with the ConfState's clause, `Img`. -/
theorem srvImageOn_Img (γ : SrvRaft) (i : w64) (D : backend.Data) :
    srvImageOn (GF := GF) γ i D ⊢
      ∃ A : List EntryModel, skelClb (GF := GF) γ.cl (A.map EntryModel.toLE) ∗
        ⌜uint.nat (metaIdx D) = A.length ∧ uint.nat i = A.length ∧
          (noAdminAbove (W64 0) A → (0 < A.length → confOf D = confAt (A.map EntryModel.toLE)) →
            Img (skelPB Conf confAt) (A.map EntryModel.toLE) (dataOfR confOf D))⌝ := by
  iintro H
  ihave H := srvImageOn_kvImgIn γ i D $$ H
  icases H with ⟨%A, %γk, Hl, %h⟩
  obtain ⟨hc0, hch, hlog, hi, hci, hk⟩ := h
  iunfold srvRLogLb at Hl
  icases Hl with ⟨Hl, %hA⟩
  iexists A
  isplitl [Hl]
  · iunfold skelClb
    simp only [srvLE, List.nil_append]
    iexact Hl
  ipureintro
  have hn : uint.nat (metaIdx D) = A.length := by
    rw [metaIdx_encMeta hci]; have : uint.Z (W64 0) = 0 := rfl; word
  refine ⟨hn, by have : uint.Z (W64 0) = 0 := rfl; word, fun hna hconf => ?_⟩
  exact (Img_of_imageOn confOf γk hc0 hch hlog A hA hi hci (hk (by rw [hc0]; exact hna)) hconf).2

end imgS

end Skel
end etcd_dist
end EtcdGrove
end Perennial