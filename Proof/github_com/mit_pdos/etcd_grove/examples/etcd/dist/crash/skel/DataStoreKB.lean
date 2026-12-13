/- Lean-first (no Rocq counterpart).

**D10's payload: the data store's current data, as the backend's crash-mode payload** (K3 row D10; I-B, I-L, I-S;
shape S2 of the skeleton: the data directory's abstract state `d0` frozen at the backend's open, the current data in
the backend's payload, `skel/MemberCrash.lean`'s `dataStoreR_crash.spec`). Over K1's structural view (`skelP`,
`dataAOf`: the stored index and the pre-`Create` class; ledger 2026-12-12, "R1 (B1/B8 amendment)"): the file's content
is in its certificate (`dbCert`), applied where recovery consumes it:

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

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MapsLaws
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

/-- **`MOk` reassembled at the crash** (D10, ruled 2026-12-11): I-L's backend half (both data of the crash record
images of `C`), with I-S's snapshot directory (the received images are images, each at an index at least its own
record's; the rename's record received, and every record below it or received) and the seam's floor (`dbOK` per
record), gives K1's slice `MOk` of the directory at the record `(Dl, Dn)`. -/
theorem MOk_of_backendHalf (d0 : DA) (C : List LogEntry) (A : List Nat) {Dl Dn : backend.Data}
    (hl : Img skelP C (dataOf Dl)) (hn : Img skelP C (dataOf Dn))
    (hs : ∀ j D, (dataAOf (daCur d0 Dl Dn)).snaps j = some D → Img skelP C D ∧ j ≤ D.ci)
    (hok : ∀ j ∈ A, Skel.Model.dbOK skelP (dataAOf (daCur d0 Dl Dn)) j)
    (hren : ∀ k, (dataAOf (daCur d0 Dl Dn)).ren = some k →
      Skel.Model.snapsHas (dataAOf (daCur d0 Dl Dn)) k ∧
        ∀ j ∈ A, j ≤ k ∨ Skel.Model.snapsHas (dataAOf (daCur d0 Dl Dn)) j) :
    MOk (P := skelP) C (dataAOf (daCur d0 Dl Dn)) A := by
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

/-- **The I-S tie of the provenance** (ledger 2026-12-11, route (i), 7eba5dbb8d; amendments 3, 417e3883d6, and 5,
ebc08f33148): K1's `WDOk` over `αd = dataAOf` reads the facade's own `d.prov`, so when `d.prov = some j` the
WAL's durable commit is at least `j` and the WAL has a synced record if `j > 0` (what C12's `catchUpWithBackend`,
`bootstrap.go:782-842`, needs of a renamed image). -/
theorem prov_dataAOf {w : Skel.Model.WalAbsG skelP.Md (Skel.Model.RS skelP)} {d : DA} {j : Nat}
    (h : Skel.Model.WDOk w (dataAOf d)) (hp : d.prov = some j) :
    Skel.Model.walDurCommitGe w j ∧ (0 < j → Skel.Model.walSyncedPos w) :=
  h.2 j (by simpa using hp)

/-! ### The structural readers (R1, ledger 2026-12-12 "R1 (B1/B8 amendment)"; plan v5's `V5Checks`) -/

/-- **`Img` at K1's structural view is the index bound** (I-B): what of a data `D` an image of the committed bound `C`
says is its stored index `≤ |C|` (the content is in `D`'s certificate). -/
theorem Img_dataOf_iff (C : List LogEntry) (D : backend.Data) :
    Img skelP C (dataOf D) ↔ uint.nat (metaIdx D) ≤ C.length :=
  ⟨fun h => h.1, fun h => ⟨h, trivial, fun _ => Or.inl rfl⟩⟩

/-- **K1's slice gives `Img` of the held data** (I-B, I-F; the open's `hImg`, `dataOpenB`). -/
theorem Img_of_MOk_db {C : List LogEntry} {d : DA} {A : List Nat} (hm : MOk (P := skelP) C (dataAOf d) A) :
    ∀ D, d.db = some D → Img skelP C (dataOf D) :=
  fun D hd => hm.1.1 _ (durOut_dataAOf.2 ⟨D, .inl hd, rfl⟩)

/-- **`preCreate` at K1's structural view** (I-F, D3-13): stored index 0 and a pre-`Create` image. -/
theorem preCreate_dataOf_iff (D : backend.Data) :
    Skel.Model.preCreate skelP (dataOf D) ↔ uint.nat (metaIdx D) = 0 ∧ bkPreImageU D := Iff.rfl

/-- Data whose `auth` bucket holds an auth state (`authRevisionKey` present) is not pre-`Create` (I-B). -/
theorem not_pre_of_authBucketsAt {st : auth.AuthState} {D : backend.Data} (ha : authBucketsAt st D) :
    ¬ bkPreImageU D := by
  intro hpre
  have hrev := ha.1.2.2.1
  unfold authDataOf at hrev
  have hmeta_ne : go!"auth" ≠ go_etcd_io.etcd.server.v3.storage.schema.metaName := by decide
  rcases hpre with rfl | rfl
  · simp [GMap.lookup_empty] at hrev
  · simp [GMap.lookup_insert_eq_iff, Ne.symm hmeta_ne, GMap.lookup_empty] at hrev

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **D10's payload: I-L's backend half** (I-L, I-B; ruled 2026-12-11): at some committed bound `C` (`skelClb`, I-R),
both data of the backend's crash record are images of `C` (`Img`) and the stored index does not decrease from the
durable to the pending one (`RunInv.dle`). The received images and the rename are not the payload's: `dbOK` per
record comes from the seam's floor (`SDK (srvSnapSd γd γf)`, D9), `snapsHas`/`ren` from I-S's snapshot directory, and
`MOk` is reassembled at the crash only (`MOk_of_backendHalf`). (M2, ledger 2026-12-11 "D10/D11 image row widened:
`dbCert`") Both data carry their image certificate `dbCert` (`skel/DbCert.lean`), at the provenance `r` of the
session's renamed image (`WDOk`'s; a commit point's new data holds it at any `r`, `dbCert_none`). (ledger 2026-12-12,
kveq-c's issue 6) A pending data distinct from the durable one is a commit point's: it keeps its certificate without
provenance (`dsIC`'s). The born store uses this extra certificate only when the K1 projection changes. -/
def dsKB (γ : SrvRaft) (r : Option Nat) (Dl Dn : backend.Data) : IProp GF :=
  iprop(∃ C : List LogEntry, skelClb γ.cl C ∗
    ⌜Img skelP C (dataOf Dl) ∧ Img skelP C (dataOf Dn) ∧
      uint.nat (metaIdx Dl) ≤ uint.nat (metaIdx Dn)⌝ ∗ dbCert γ r Dl ∗ dbCert γ r Dn ∗
    (⌜Dn ≠ Dl⌝ → dbCert γ none Dn))

/-- **D10's certificate** (I-L's consequence I-B at a commit point; see the module docstring): with (M2) the new
data's image certificate, without provenance (`dbCert γ none S`: a commit point's data was not renamed). -/
def dsIC (γ : SrvRaft) (Dn S : backend.Data) : IProp GF :=
  iprop(∃ C : List LogEntry, skelClb γ.cl C ∗
    ⌜Img skelP C (dataOf S) ∧ uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx S)⌝ ∗
    dbCert γ none S)

instance dsIC_persistent (γ : SrvRaft) (Dn S : backend.Data) :
    Persistent (dsIC (GF := GF) γ Dn S) := by
  unfold dsIC; infer_instance

variable (γ : SrvRaft) (r : Option Nat)

/-- **The resync** (`kbSyncI`; `tx.go:615-624`, the commit's data durable). -/
theorem dsKB_sync :
    ⊢ backend.kbSyncI (dsKB (GF := GF) γ r) (fun _ => iprop(True)) := by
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
    ⊢ backend.kbStepI (dsKB (GF := GF) γ r) (dsIC γ) := by
  iunfold backend.kbStepI
  iintro !> %Dl %Dn %S HK #Hic
  iunfold dsKB at HK
  icases HK with ⟨%C, Hc, %hM, #Hl, #Hn, #Hnn⟩
  iunfold dsIC at Hic
  icases Hic with ⟨%C', #Hc', ⟨%hI, %hle⟩, #HS0⟩
  ihave #HS := (dbCert_none γ r S) $$ HS0
  ihave #Hc := Hc
  have hlaw : ⊢ skelClb (GF := GF) γ.cl C -∗ skelClb γ.cl C' -∗ ⌜C <+: C' ∨ C' <+: C⌝ :=
    skelK_Clb_cmp (GF := GF) γ.cl C C'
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


section imgM
open Iris Iris.BI Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **A certified image's index and class** (I-S, I-B): `srvImageM γ i D` gives `metaIdx D = i` (the meta bucket's
`consistent_index`) and `D` off the pre-`Create` class (its `auth` bucket), at every `i`, `0` included. -/
theorem srvImageM_meta_not_pre (γ : SrvRaft) (i : w64) (D : backend.Data) :
    srvImageM (GF := GF) γ i D ⊢ ⌜metaIdx D = i ∧ ¬ bkPreImageU D⌝ := by
  unfold srvImageM srvImageOn dbImageOn
  iintro ⟨⟨%γk, -, %A, %u, -, ⟨-, %hrest, -, -⟩, -⟩, -⟩
  ipureintro
  exact ⟨metaIdx_encMeta hrest.1, not_pre_of_authBucketsAt hrest.2.2.2⟩

/-- **Two images certified at one index agree at K1's view** (I-S; the born store's `hDet` at
`eqD D D' := dataOf D = dataOf D'`, `dataStoreB_crash`'s premise): no claim on their bytes. -/
theorem srvImageM_dataOf_det (γ : SrvRaft) :
    ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), srvImageM (GF := GF) γ k D1 -∗
      srvImageM γ k D2 -∗ ⌜dataOf D1 = dataOf D2⌝) := by
  imodintro
  iintro %k %D1 %D2 H1 H2
  ihave %ha := srvImageM_meta_not_pre γ k D1 $$ H1
  ihave %hb := srvImageM_meta_not_pre γ k D2 $$ H2
  ipureintro
  unfold dataOf
  rw [ha.1, hb.1, propext (iff_of_false ha.2 hb.2)]

end imgM

end Skel
end etcd_dist
end EtcdGrove
end Perennial