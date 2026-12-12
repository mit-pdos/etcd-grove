/- Lean-first (no Rocq counterpart).

**D10's payload: the data store's current data, as the backend's crash-mode payload** (K3 row D10; I-B, I-L, I-S;
shape S2 of the skeleton: the data directory's abstract state `d0` frozen at the backend's open, the current data in
the backend's payload, `skel/MemberCrash.lean`'s `dataStoreR_crash.spec`). Over the real image (`skelPB`,
`dataAOfR confOf`, `skel/MapsR.lean`):

* `daCur d0 Dl Dn`: the directory with the backend's crash record `(Dl, Dn)` (bbolt's `boltCrashRec`: a crash leaves
  `Dl` or `Dn`) as its durable and pending data, the received images and the rename `d0`'s;
* `dsKB`: the payload `KB Dl Dn` (`cmtInvKc`'s client payload), I-L's backend half: at some committed bound `C`
  (`skelClb`, I-R), both data are images of `C` and the stored index is ordered; `MOk` is reassembled at the crash
  (`MOk_of_backendHalf`) with I-S's snapshot directory and the seam's floor (ruled 2026-12-11);
* `dsIC`: the certificate `IC Dn S` a commit point owes for its new data `S` (`kbIcLaw`'s, which D11's I-L per session
  discharges): `S` is an image of a committed bound (`Img`) and its stored index is at least `Dn`'s (the consistent
  index only grows between installs, `RunInv.dle`);
* `dsKB_step`, `dsKB_sync`: the payload's client laws `kbStepI dsKB dsIC`, `kbSyncI dsKB (fun _ => True)`, from
  `Img_prefix` and B10 (two bounds are comparable).

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MapsLawsR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.DbCert
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.Slices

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

open Classical in
/-- **The directory at the backend's crash record `(Dl, Dn)`** (I-B; `tx.go:615-624`): `Dl` durable, `Dn` pending
unless it is `Dl`; the received images and the rename the frozen `d0`'s. -/
def daCur (d0 : DA) (Dl Dn : backend.Data) : DA :=
  { d0 with db := some Dl, pend := if Dn = Dl then none else some Dn }

theorem daCur_same (d0 : DA) (D : backend.Data) : daCur d0 D D = { d0 with db := some D, pend := none } := by
  simp [daCur]

theorem daCur_ne (d0 : DA) {Dl Dn : backend.Data} (h : Dn ≠ Dl) :
    daCur d0 Dl Dn = { d0 with db := some Dl, pend := some Dn } := by
  simp [daCur, h]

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

/-- **`MOk` reassembled at the crash** (D10, ruled 2026-12-11): I-L's backend half (both data of the crash record
images of `C`), with I-S's snapshot directory (the received images are images, each at an index at least its own
record's; the rename's record received, and every record below it or received) and the seam's floor (`dbOK` per
record), gives K1's slice `MOk` of the directory at the record `(Dl, Dn)`. -/
theorem MOk_of_backendHalf {Conf : Type} {confAt : List LogEntry → Conf} (confOf : backend.Data → Conf)
    (d0 : DA) (C : List LogEntry) (A : List Nat) {Dl Dn : backend.Data}
    (hl : Img (skelPB Conf confAt) C (dataOfR confOf Dl)) (hn : Img (skelPB Conf confAt) C (dataOfR confOf Dn))
    (hs : ∀ j D, (dataAOfR (confAt := confAt) confOf (daCur d0 Dl Dn)).snaps j = some D →
      Img (skelPB Conf confAt) C D ∧ j ≤ D.ci)
    (hok : ∀ j ∈ A, Skel.Model.dbOK (skelPB Conf confAt) (dataAOfR confOf (daCur d0 Dl Dn)) j)
    (hren : ∀ k, (dataAOfR (confAt := confAt) confOf (daCur d0 Dl Dn)).ren = some k →
      Skel.Model.snapsHas (dataAOfR (confAt := confAt) confOf (daCur d0 Dl Dn)) k ∧
        ∀ j ∈ A, j ≤ k ∨ Skel.Model.snapsHas (dataAOfR (confAt := confAt) confOf (daCur d0 Dl Dn)) j) :
    MOk (P := skelPB Conf confAt) C (dataAOfR confOf (daCur d0 Dl Dn)) A := by
  refine ⟨⟨fun D hD => ?_, fun j D h => (hs j D h).1⟩, fun j D h => (hs j D h).2, by simp [daCur], hok, hren⟩
  rcases hD with h | h
  · simp [daCur] at h; subst h; exact hl
  · by_cases he : Dn = Dl
    · simp [daCur, he] at h
    · simp [daCur, he] at h; subst h; exact hn

/-- The stored index of data whose `consistent_index` key is `encMeta i` is `i` (as `metaIdxOf_encMeta`). -/
theorem metaIdx_encMeta {D : backend.Data} {i : w64}
    (h : backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta i) : metaIdx D = i := by
  unfold metaIdx
  rw [h]
  unfold encMeta
  by_cases h0 : i = W64 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    rw [List.take_of_length_le (Nat.le_of_eq (u64Be_length _)), beToU64_u64Be]

/-- Data with a `consistent_index` key is not pre-`Create` (`bkPreImageU`: empty, or an empty `meta` bucket). -/
theorem not_pre_of_ci {D : backend.Data} {v : GoString}
    (h : backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = some v) : ¬ bkPreImageU D := by
  rintro (rfl | rfl) <;> simp [backend.dget] at h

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

/-- **The I-S tie of the provenance** (ledger 2026-12-11, route (i), 7eba5dbb8d; amendment 3, 417e3883d6): K1's `WDOk`
over `αd = dataAOfR confOf` reads the facade's own `d.prov`, so when `d.prov = some j` the backend in `db` stores
index `j` (`metaIdx`, `dsRt`'s third arm `r = some (metaIdx D)` at `r := d.prov`) and the WAL's durable commit is at
least `j` (what C12's `catchUpWithBackend`, `bootstrap.go:782-842`, needs of a renamed image). -/
theorem prov_dataAOfR {Conf : Type} {confAt : List LogEntry → Conf} (confOf : backend.Data → Conf)
    {w : Skel.Model.WalAbsG (skelPB Conf confAt).Md (Skel.Model.RS (skelPB Conf confAt))} {d : DA} {j : Nat}
    (h : Skel.Model.WDOk w (dataAOfR (confAt := confAt) confOf d)) (hp : d.prov = some j) :
    Skel.Model.walDurCommitGe w j ∧ (0 < j → Skel.Model.walSyncedPos w) ∧
      ∃ D, d.db = some D ∧ uint.nat (metaIdx D) = j := by
  obtain ⟨a, b, D, hD, hc⟩ := h.2 j (by simpa using hp)
  refine ⟨a, b, ?_⟩
  cases hdb : d.db with
  | none => rw [dataAOfR_db, hdb] at hD; cases hD
  | some D0 =>
    rw [dataAOfR_db, hdb] at hD
    cases hD
    exact ⟨D0, rfl, hc⟩

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {Conf : Type} {confAt : List LogEntry → Conf}

/-- **D10's payload: I-L's backend half** (I-L, I-B; ruled 2026-12-11): at some committed bound `C` (`skelClb`, I-R),
both data of the backend's crash record are images of `C` (`Img`) and the stored index does not decrease from the
durable to the pending one (`RunInv.dle`). The received images and the rename are not the payload's: `dbOK` per
record comes from the seam's floor (`SDK (srvSnapSd γd γf)`, D9), `snapsHas`/`ren` from I-S's snapshot directory, and
`MOk` is reassembled at the crash only (`MOk_of_backendHalf`). (M2, ledger 2026-12-11 "D10/D11 image row widened:
`dbCert`") Both data carry their image certificate `dbCert` (`skel/DbCert.lean`), at the provenance `r` of the
session's renamed image (`WDOk`'s; a commit point's new data holds it at any `r`, `dbCert_none`). (ledger 2026-12-12,
kveq-c's issue 6) A pending data distinct from the durable one is a commit point's: it keeps its certificate without
provenance (`dsIC`'s), which a crash leaving it (`daRest`, `prov = none`) needs. -/
def dsKB (γ : SrvRaft) (r : Option Nat) (confOf : backend.Data → Conf) (Dl Dn : backend.Data) : IProp GF :=
  iprop(∃ C : List LogEntry, skelClb γ.cl C ∗
    ⌜Img (skelPB Conf confAt) C (dataOfR confOf Dl) ∧ Img (skelPB Conf confAt) C (dataOfR confOf Dn) ∧
      uint.nat (metaIdx Dl) ≤ uint.nat (metaIdx Dn)⌝ ∗ dbCert γ r Dl ∗ dbCert γ r Dn ∗
    (⌜Dn ≠ Dl⌝ → dbCert γ none Dn))

/-- **D10's certificate** (I-L's consequence I-B at a commit point; see the module docstring): with (M2) the new
data's image certificate, without provenance (`dbCert γ none S`: a commit point's data was not renamed). -/
def dsIC (γ : SrvRaft) (confOf : backend.Data → Conf) (Dn S : backend.Data) : IProp GF :=
  iprop(∃ C : List LogEntry, skelClb γ.cl C ∗
    ⌜Img (skelPB Conf confAt) C (dataOfR confOf S) ∧ uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx S)⌝ ∗
    dbCert γ none S)

instance dsIC_persistent (γ : SrvRaft) (confOf : backend.Data → Conf) (Dn S : backend.Data) :
    Persistent (dsIC (GF := GF) (confAt := confAt) γ confOf Dn S) := by
  unfold dsIC; infer_instance

variable (γ : SrvRaft) (r : Option Nat) (confOf : backend.Data → Conf)

/-- **The resync** (`kbSyncI`; `tx.go:615-624`, the commit's data durable). -/
theorem dsKB_sync :
    ⊢ backend.kbSyncI (dsKB (GF := GF) (confAt := confAt) γ r confOf) (fun _ => iprop(True)) := by
  iunfold backend.kbSyncI
  iintro !> %Dl %Dn HK
  iunfold dsKB at HK
  icases HK with ⟨%C, Hc, %hM, -, #Hn, -⟩
  imodintro
  iunfold dsKB
  isplitl [Hc]
  · iexists C; iframe Hc; isplitr
    · ipureintro; exact ⟨hM.2.1, hM.2.1, Nat.le_refl _⟩
    · isplitl; iexact Hn; isplitl; iexact Hn
      iintro %h; exact absurd rfl h
  · iintro !>; ipureintro; trivial

/-- **A commit** (`kbStepI`; `tx.go:615-624`, `batch_tx.go:111-129`): the pending data becomes durable, the new data
`S`, an image whose index is at least the pending one's, pending, at the longer of the two committed bounds (B10,
`Img_prefix`). -/
theorem dsKB_step :
    ⊢ backend.kbStepI (dsKB (GF := GF) (confAt := confAt) γ r confOf) (dsIC (confAt := confAt) γ confOf) := by
  iunfold backend.kbStepI
  iintro !> %Dl %Dn %S HK #Hic
  iunfold dsKB at HK
  icases HK with ⟨%C, Hc, %hM, #Hl, #Hn, #Hnn⟩
  iunfold dsIC at Hic
  icases Hic with ⟨%C', #Hc', ⟨%hI, %hle⟩, #HS0⟩
  ihave #HS := (dbCert_none γ r S) $$ HS0
  ihave #Hc := Hc
  have hlaw : ⊢ skelClb (GF := GF) γ.cl C -∗ skelClb γ.cl C' -∗ ⌜C <+: C' ∨ C' <+: C⌝ :=
    skelKR_Clb_cmp (GF := GF) (confAt := confAt) γ.cl confOf C C'
  icases hlaw $$ Hc Hc' with %hcmp
  imodintro
  iunfold dsKB
  obtain ⟨hl, hn, ho⟩ := hM
  by_cases hS : S = Dn
  · subst hS
    rw [ite_eq_left rfl]
    iexists C; iframe Hc; isplitr
    · ipureintro; exact ⟨hl, hn, ho⟩
    · isplitl; iexact Hl; isplitl; iexact Hn; iexact Hnn
  · rw [ite_eq_right hS]
    rcases hcmp with hp | hp
    · iexists C'; iframe Hc'; isplitr
      · ipureintro; exact ⟨Skel.Model.Img_prefix hp hn, hI, hle⟩
      · isplitl; iexact Hn; isplitl; iexact HS
        iintro -; iexact HS0
    · iexists C; iframe Hc; isplitr
      · ipureintro; exact ⟨hn, Skel.Model.Img_prefix hp hI, hle⟩
      · isplitl; iexact Hn; isplitl; iexact HS
        iintro -; iexact HS0

end defs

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
