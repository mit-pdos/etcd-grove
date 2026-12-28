/- Lean-first (no Rocq counterpart).

**W68 realization: `Robust.mrReadTx.law`, `Robust.bcsBuild.law`, `borrowBR_realAt`, and v6.1 Test #4**
(I-B, I-CU, W68; #92 7658789004, 7658801554, 7658817361, 7658845732).

Discharges both C12 backend laws (`Robust.mrReadTx.law` and `Robust.bcsBuild.law`) over the actual
borrowed reader resources of an opened restart backend, with ZERO ghost cells, ZERO lent modes,
ZERO edits to `Model2.okKey` (preserving `backend-il-s3`'s `hkSC` invariant on buffered term writes),
and ZERO TCB row moves:
* `realBRAt`: holds the linear borrowed resources (`metaSlot d.γB d.P d.be`, `rbOwnIn memberBkts`,
  `rbClaimToks memberBkts`, `applyThread γA ⟨k, γA.m0.1, 0, false⟩`, `ciRaftTerm γA.ci 0`) plus
  persistent `consInv`, `isBackend`, and pure data/decode facts.
* `realMRAt`: persistent `bootMetaAtRT0 γA d.γB d.P d.be be` (pre-`SetRaftTerm` observation, locked reads at a
  window state, W68 lead 3).
* `mrReadTx_realAt`: proves `Robust.mrReadTx.law (realBRAt ...) (realMRAt ...)` using
  `bootMetaAtRT0` + `metaReadTxR_frame` + `metaReadTxR_equiv_RT`, returning every linear
  resource intact in `BR` on `RUnlock`.
* `bcsBuild_realAt`: proves `Robust.bcsBuild.law (realBRAt ...)` directly from
  `MetaReadRBackend.buildConfStateFromV3store_slot` (single reader slot, returning `BR` intact).
* `borrowBR_realAt`: pure Iris framing carving `realBRAt` out of `bootBackendRowsRX ∗ bootBackendNewIn`
  and restoring `bootBackendRowsRX ∗ bootBackendNewIn` intact when `catchUpWithBackend` returns `BR`.
* `test4_posSnap_hkSC_compat`: v6.1 Test #4 exit check — on a positive snapshot (`0 < metaIdx Dn`),
  simultaneously establishes `mrReadTx.law`, `bcsBuild.law`, `borrowBR_realAt`, and
  `(KBReal.P d).ok meta raftTermKeyBytes = false` (`hkSC` / `CindexBackend.lean:871`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.Ops
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.C12ReadTx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadRBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaRT0
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CISaved
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBkts

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex

section realW68
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The already-proved callee specs needed by `buildConfStateFromV3store.wp_proofSlot`** (I-B, I-CU, W68;
every field is already proved in `Link.lean`, zero `?` laws). -/
structure bcsSlotCallees : Prop where
  hNMB : schema.NewMembershipBackend.spec (GF := GF) (hG := hG)
  hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG)
  hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG)
  hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG)
  hFE : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG)
  hURM : schema.UnsafeReadMembers.spec (GF := GF) (hG := hG)
  hP : schema.mustParseMemberIDFromBytes.spec (GF := GF) (hG := hG)
  hID : schema.bucket.ID.spec (GF := GF) (hG := hG)
  hName : schema.bucket.Name.spec (GF := GF) (hG := hG)
  hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)

/-- **Concrete linear borrowed backend resources for `catchUpWithBackend`** (I-B, I-CU, W68):
parameterized directly by the opened backend's fixed names `(γA, d, W, Pk, k, Lk)` (no existentials,
no ghost cell, no lent mode). Holds the borrowed reader slot (`metaSlot`), idle member-bucket
ownership (`rbOwnIn`), member-bucket claim tokens (`rbClaimToks`), `applyThread` at boot-window
state `k`, and `ciRaftTerm 0` (strictly pre-`SetRaftTerm`), plus persistent `consInv` and `isBackend`. -/
def realBRAt (γA : ApplyNames) (d : mvcc.KBReal) (W Pk : IProp GF) (k : w64) (Lk : TLink GF)
    (_γd : GName) (be : GoInterface) (D : backend.Data)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(⌜be = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
      bootBackendDataR γA D ∧ γA.m0.1 = Skel.metaIdx D ∧ (k = γA.m0.1 ∨ k = W64 0) ∧
      membership.membersDecode (backend.rbData d.P D) ∧
      d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI⌝ ∗
    inv applyN (consInv γA TRow.triv Lk) ∗
    backend.isBackend d.γB d.P W Pk d.be Pr ∗
    metaSlot d.γB d.P d.be ∗
    backend.rbOwnIn d.γB membership.memberBkts (backend.rbData d.P D) ∗
    backend.rbClaimToks d.γB d.P membership.memberBkts ∗
    applyThread γA ⟨k, γA.m0.1, W64 0, false⟩ ∗
    ciRaftTerm γA.ci (W64 0))

/-- **Concrete persistent pre-`SetRaftTerm` meta-read capability for `catchUpWithBackend`** (I-B, I-CU, W68). -/
def realMRAt (γA : ApplyNames) (d : mvcc.KBReal)
    (_γd : GName) (be : GoInterface) (_D : backend.Data) : IProp GF :=
  bootMetaAtRT0 γA d.γB d.P d.be be

instance realMRAt_persistent (γA : ApplyNames) (d : mvcc.KBReal) (γd : GName)
    (be : GoInterface) (D : backend.Data) :
    Persistent (realMRAt (GF := GF) γA d γd be D) := by
  unfold realMRAt; infer_instance

/-- **Pure fact: `γA.m0 = (metaIdx D, metaTermOf D)` from `metaIs D γA.m0`** (I-B, I-CU). -/
private theorem m0_eq_of_metaIs {D : backend.Data} {m0 : MetaCI}
    (hm : metaIs D m0) (h1 : m0.1 = Skel.metaIdx D) :
    m0 = (Skel.metaIdx D, metaTermOf D) := by
  rcases m0 with ⟨i, t⟩
  simp only at h1
  subst h1
  congr 1
  obtain ⟨-, ht⟩ := hm
  unfold metaTermOf
  rw [ht]
  unfold encMeta
  by_cases h0 : t = W64 0
  · rw [ite_eq_left h0]; exact h0
  · rw [ite_eq_right h0]
    show t = beToU64 ((u64Be t).take 8)
    rw [List.take_of_length_le (by simp [u64Be_length]), beToU64_u64Be]

/-- **W68 Part 1: `Robust.mrReadTx.law` proved over `realBRAt` and `realMRAt`** (I-B, I-CU, W68):
uses `bootMetaAtRT0` at the window state (pre-`SetRaftTerm` observation, keeping `Model2.okKey` untouched for `hkSC`)
and frames the extra linear reader resources (`rbOwnIn`, `rbClaimToks`) into `metaReadTxR` so
`RT = realBRAt` directly and every linear resource is returned intact on `RUnlock`. -/
theorem mrReadTx_realAt (γA : ApplyNames) (d : mvcc.KBReal) (W Pk : IProp GF) (k : w64) (Lk : TLink GF)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) :
    Robust.mrReadTx.law (GF := GF) (fun γd be D => realBRAt γA d W Pk k Lk γd be D Pr) (realMRAt γA d) := by
  constructor
  · intro γd be D
    iintro HBR
    iunfold realBRAt at HBR
    icases HBR with ⟨%Hp, #Hcons, #HB, Hslot, Hrb, Hcl, Hthr, Hrt⟩
    isplitl [Hslot Hrb Hcl Hthr Hrt]
    · dsimp only; iunfold realBRAt
      iframe Hcons HB Hslot Hrb Hcl Hthr Hrt
      ipureintro; exact Hp
    · ipureintro
      exact ⟨⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty, #d.be⟩, Hp.1⟩
  · intro γd bi D
    iintro %Φ ⟨HBR, #HMR⟩ HΦ
    iunfold realBRAt at HBR
    icases HBR with ⟨%Hp, #Hcons, #HB, Hslot, Hrb, Hcl, Hthr, Hrt⟩
    obtain ⟨Hbe, Hbd, Hm0i, Hk, Hdec, Hm, Hmr⟩ := Hp
    have hbi : interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be =
        GoInterface.ok bi := Hbe.symm
    have hwin : bootWinSt γA ⟨k, γA.m0.1, W64 0, false⟩ := ⟨rfl, Hk.symm⟩
    have hm0eq : γA.m0 = (Skel.metaIdx D, metaTermOf D) := m0_eq_of_metaIs Hbd.1 Hm0i
    iunfold realMRAt at HMR
    ihave #HMR' := HMR
    iunfold bootMetaAtRT0 at HMR'
    icases HMR' with ⟨%Hb0, #HMa⟩
    ihave #Hmb := HMa $$ %(⟨k, γA.m0.1, W64 0, false⟩ : ApplyState) %hwin
    iunfold isMetaBackendRL at Hmb
    icases Hmb with ⟨%bi', %Hbi', #HR⟩
    obtain rfl : bi = bi' := by
      have h := Hb0.trans Hbi'
      injection h
    wp_apply HR as %rt #Htx
    -- Frame `rbOwnIn ∗ rbClaimToks` onto `metaReadTxR` and equivalence `RT` to `realBRAt`!
    ihave #HtxF := metaReadTxR_frame rt (⊤ \ ↑applyN) (pureMeta γA.m0)
      iprop(iprop(metaSlot d.γB d.P d.be ∗ ciRaftTerm γA.ci (W64 0)) ∗ applyThread γA ⟨k, γA.m0.1, W64 0, false⟩)
      iprop(backend.rbOwnIn d.γB membership.memberBkts (backend.rbData d.P D) ∗
        backend.rbClaimToks d.γB d.P membership.memberBkts)
      (fun x => iprop(⌜x = γA.ph.rk0⌝)) $$ Htx
    ihave #HtxBR : metaReadTxR rt (⊤ \ ↑applyN) (pureMeta γA.m0)
        (realBRAt γA d W Pk k Lk γd (GoInterface.ok bi) D Pr) (fun x => iprop(⌜x = γA.ph.rk0⌝)) $$ []
    · iunfold metaReadTxR at HtxF
      iunfold metaReadTxR
      iintro !> %Ψ !> HBR0 HΨ
      iunfold realBRAt at HBR0
      icases HBR0 with ⟨-, -, -, Hs, Hr, Hc, Ht, Hrt'⟩
      wp_apply HtxF $$ [Hs Hrt' Ht Hr Hc] as ⟨%Tok, HTok, #Hrd, #Hsv, #HrtR, #HRU⟩
      · iframe Hs Hrt' Ht Hr Hc
      iapply HΨ
      iexists Tok
      iframe HTok Hrd Hsv HrtR
      iintro !> %Ψ' !> HTok HΨ'
      wp_apply HRU $$ [$HTok] as ⟨⟨⟨Hs, Hrt'⟩, Ht⟩, ⟨Hr, Hc⟩⟩
      iapply HΨ'
      iunfold realBRAt
      iframe Hcons HB Hs Hr Hc Ht Hrt'
      ipureintro; exact ⟨Hbe, Hbd, Hm0i, Hk, Hdec, Hm, Hmr⟩
    iapply HΦ
    isplitl [Hslot Hrb Hcl Hthr Hrt]
    · dsimp only; iunfold realBRAt
      iframe Hcons HB Hslot Hrb Hcl Hthr Hrt
      ipureintro; exact ⟨Hbe, Hbd, Hm0i, Hk, Hdec, Hm, Hmr⟩
    isplitr
    · iunfold realMRAt; iexact HMR
    iexists (⊤ \ ↑applyN), (pureMeta γA.m0), (fun x => iprop(⌜x = γA.ph.rk0⌝))
    iframe HtxBR
    isplitr
    · iintro !>
      iapply fupd_mask_intro (show (⊤ \ ↑applyN) ⊆ (⊤ : CoPset) from fun _ _ => CoPset.mem_full)
      iintro Hcl'
      iexists γA.m0
      isplitr; · ipureintro; rfl
      isplitr; · ipureintro; exact hm0eq
      iintro -
      imod Hcl' with -
      imodintro; itrivial
    · iintro !> %x %hx
      ipureintro; rw [hx]; exact Hbd.2.symm

/-- **W68 Part 2: `Robust.bcsBuild.law` proved over `realBRAt`** (I-B, I-CU, W68):
directly invokes `MetaReadRBackend.buildConfStateFromV3store_slot` using the borrowed single
reader slot (`metaSlot`), `rbOwnIn`, and `rbClaimToks`, returning `realBRAt` intact. -/
theorem bcsBuild_realAt [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hC : bcsSlotCallees (GF := GF) (hG := hG))
    (γA : ApplyNames) (d : mvcc.KBReal) (W Pk : IProp GF) (k : w64) (Lk : TLink GF)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) :
    Robust.bcsBuild.law (GF := GF) (fun γd be D => realBRAt γA d W Pk k Lk γd be D Pr) := by
  intro γd bi D lg
  iintro %Φ ⟨#Hpkg, %Hlgnn, HBR⟩ HΦ
  iunfold realBRAt at HBR
  icases HBR with ⟨%Hp, #Hcons, #HB, Hslot, Hrb, Hcl, Hthr, Hrt⟩
  obtain ⟨Hbe, Hbd, Hm0i, Hk, Hdec, Hm, Hmr⟩ := Hp
  iunfold metaSlot at Hslot
  icases Hslot with ⟨Hrd, Ho⟩
  have hDm : (D.lookup go!"members").getD ∅ = ((backend.rbData d.P D).lookup go!"members").getD ∅ := by
    rw [backend.rbData_lookup, ite_eq_left (schema.kb_RB d go!"members" (by decide))]
  have hbe' := Hbe
  rw [Hbe]
  wp_apply (buildConfStateFromV3store.wp_proofSlot hC.hNMB hC.hRT hC.hRL hC.hRU hC.hFE hC.hURM hC.hP
      hC.hID hC.hName hC.hSafe lg d W Pk backend.rdOpen D (backend.rbData d.P D) Hdec hDm Hm Hmr Pr)
    $$ [Hrd Ho Hcl Hrb] as %cs ⟨Hrd, Ho, Hcl, Hrb, Hpost⟩
  · iframe Hrd Ho Hcl Hrb HB
    ipureintro; exact Hlgnn
  iapply HΦ
  iframe Hpost
  dsimp only; iunfold realBRAt
  iframe Hcons HB Hrb Hcl Hthr Hrt
  isplitr
  · ipureintro; exact ⟨rfl, Hbd, Hm0i, Hk, Hdec, Hm, Hmr⟩
  · iunfold metaSlot; iframe Hrd Ho

/-- **W68 Part 3: Borrowing `realBRAt` out of `bootBackendRowsRX ∗ bootBackendNewIn` and returning it intact**
(I-B, I-CU, W68; #92 7658801554): ordinary Iris framing inside `walFromSnapR_wp` (no ghost cell, no lent mode).
Carves out one reader slot (`rdTok ∗ bOpen rdOpen`), `rbOwnIn memberBkts`, `rbClaimToks memberBkts`,
`applyThread`, and `ciRaftTerm 0`, and reassembles `bootBackendRowsRX ∗ bootBackendNewIn` intact on return. -/
theorem borrowBR_realAt (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (cl : Cluster) (N : Nat) (γd : GName) (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc)
    (d : mvcc.KBReal) (Dn : backend.Data) (tg : Option Fs.Ino) (Hp : IProp GF) (Lk : TLink GF) {rd : Bool}
    (Ir : backend.BNames → IProp GF)
    (hbd : bootBackendDataR γA Dn) (hm0 : γA.m0.1 = Skel.metaIdx Dn)
    (hdec : membership.membersDecode (backend.rbData d.P Dn))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) :
    bootBackendRowsRX (GF := GF) cfg bk γA cil d cl Hp Lk rd ∗
        bootBackendNewIn cl N γA d Dn tg (Ir := Ir) (Pr := Pr) (Hk := Hk) ⊢
      ∃ k : w64,
        realBRAt γA d (mvcc.api.mvccW d.gx)
          (batchLockInv γA (metaTMR cl γA.ph d.γB d.P (Ir d.γB))) k Lk γd bk.be' Dn Pr ∗
        (realBRAt γA d (mvcc.api.mvccW d.gx)
            (batchLockInv γA (metaTMR cl γA.ph d.γB d.P (Ir d.γB))) k Lk γd bk.be' Dn Pr -∗
          bootBackendRowsRX cfg bk γA cil d cl Hp Lk rd ∗
          bootBackendNewIn cl N γA d Dn tg (Ir := Ir) (Pr := Pr) (Hk := Hk)) := by
  iintro ⟨Hrows, Hnew⟩
  iunfold bootBackendRowsRX at Hrows
  iNamed Hrows
  icases Hthr with ⟨%k, Hat, %hk, #Hsup⟩
  iunfold bootBackendNewIn at Hnew
  icases Hnew with ⟨Hn, Hcm, Hck⟩
  iunfold bootNewPostIn at Hn
  icases Hn with ⟨#HB, #HSC, HK, HV, HH, HRB, HRd, HDl, HFk, HSr, HClo, HOk⟩
  iunfold bootLeft at HK
  icases HK with ⟨Hwb, HO⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HRd with ⟨HRd, Hrd1⟩
  icases (backend.bOpen_one_shares d.γB).1 $$ HO with ⟨HOh, HOs⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HOs with ⟨HOs, HO1⟩
  icases (backend.rbOwnIn_split_compl d.γB membership.memberBkts (backend.rbData d.P Dn)).1 $$ HRB
    with ⟨HRBm, HRBo⟩
  have Hbe1 := Hbe.1
  have HbeM := Hbe.2.2.2.2.2.2.2.2.2.2.2.1
  have HbeR := Hbe.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- (D11 (b) layer 2) the creation's backend is at its hooks' held resources (`isBackendS`); `realBRAt` takes the plain one
  ihave #HBp := backend.isBackendS_isBackend d.γB d.P _ _ _ _ d.be Pr $$ HB
  iexists k
  isplitl [Hrd1 HO1 HRBm Hcm Hat Hrt]
  · iunfold realBRAt
    iframe Hcons HBp HRBm Hcm Hat Hrt
    isplitr
    · ipureintro; exact ⟨Hbe1, hbd, hm0, hk, hdec, HbeM, HbeR⟩
    · iunfold metaSlot; iframe Hrd1 HO1
  · iintro HBR
    iunfold realBRAt at HBR
    icases HBR with ⟨-, -, -, Hslot, HRBm, Hcm, Hat, Hrt⟩
    iunfold metaSlot at Hslot
    icases Hslot with ⟨Hrd1, HO1⟩
    ihave HRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HRd Hrd1]
    · iframe HRd Hrd1
    ihave HOs := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HOs HO1]
    · iframe HOs HO1
    ihave HO := (backend.bOpen_one_shares d.γB).2 $$ [HOh HOs]
    · iframe HOh HOs
    ihave HRB := (backend.rbOwnIn_split_compl d.γB membership.memberBkts (backend.rbData d.P Dn)).2 $$ [HRBm HRBo]
    · iframe HRBm HRBo
    isplitl [Hat Happ Hown Hrt HmetaB Hlate Hpath]
    · iunfold bootBackendRowsRX
      iframe Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hcons Hbh HbootM HbootRT0 HmetaSnap HhkAt Hbfile
      isplitr; · ipureintro; exact Hci
      isplitl [Hat]
      · iexists k; iframe Hat Hsup; ipureintro; exact hk
      ipureintro; exact ⟨HγB, Hbe⟩
    · iunfold bootBackendNewIn
      iframe Hcm Hck
      iunfold bootNewPostIn
      iframe HB HSC HV HH HRB HRd HDl HFk HSr HClo HOk
      iunfold bootLeft
      iframe Hwb HO

/-- **v6.1 Test #4 exit check: positive-snapshot read + buffered term write (`hkSC`) simultaneously**
(I-B, I-CU, W68; #92 7658845732): on a positive snapshot backend (`0 < uint.nat (metaIdx Dn)`),
1. `(mvcc.KBReal.P d).ok meta raftTermKeyBytes = false` holds (so `backend-il-s3`'s `hkSC` and
   `CindexBackend.lean:871`'s buffered pre-commit hook term write remain 100% valid), AND
2. `Robust.mrReadTx.law` and `Robust.bcsBuild.law` BOTH hold over `realBRAt` / `realMRAt`, AND
3. `borrowBR_realAt` borrows and returns `bootBackendRowsRX ∗ bootBackendNewIn` intact. -/
theorem test4_posSnap_hkSC_compat [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hC : bcsSlotCallees (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (cl : Cluster) (N : Nat) (γd : GName) (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc)
    (d : mvcc.KBReal) (Dn : backend.Data) (tg : Option Fs.Ino) (Hp : IProp GF) (Lk : TLink GF) {rd : Bool}
    (Ir : backend.BNames → IProp GF)
    (_hpos : 0 < uint.nat (Skel.metaIdx Dn))
    (hbd : bootBackendDataR γA Dn) (hm0 : γA.m0.1 = Skel.metaIdx Dn)
    (hdec : membership.membersDecode (backend.rbData d.P Dn)) :
    (mvcc.KBReal.P d).ok go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes = false ∧
    (∀ k : w64,
      Robust.mrReadTx.law (GF := GF)
        (realBRAt γA d (mvcc.api.mvccW d.gx)
          (batchLockInv γA (metaTMR cl γA.ph d.γB d.P (Ir d.γB))) k Lk)
        (realMRAt γA d) ∧
      Robust.bcsBuild.law (GF := GF)
        (realBRAt γA d (mvcc.api.mvccW d.gx)
          (batchLockInv γA (metaTMR cl γA.ph d.γB d.P (Ir d.γB))) k Lk)) ∧
    (bootBackendRowsRX (GF := GF) cfg bk γA cil d cl Hp Lk rd ∗
        bootBackendNewIn cl N γA d Dn tg (Ir := Ir) ⊢
      ∃ k : w64,
        realBRAt γA d (mvcc.api.mvccW d.gx)
          (batchLockInv γA (metaTMR cl γA.ph d.γB d.P (Ir d.γB))) k Lk γd bk.be' Dn ∗
        (realBRAt γA d (mvcc.api.mvccW d.gx)
            (batchLockInv γA (metaTMR cl γA.ph d.γB d.P (Ir d.γB))) k Lk γd bk.be' Dn -∗
          bootBackendRowsRX cfg bk γA cil d cl Hp Lk rd ∗
          bootBackendNewIn cl N γA d Dn tg (Ir := Ir))) :=
  ⟨kbReal_ok_rt_false d,
   fun k => ⟨mrReadTx_realAt γA d _ _ k Lk, bcsBuild_realAt hC γA d _ _ k Lk⟩,
   borrowBR_realAt cfg cl N γd bk γA cil d Dn tg Hp Lk Ir hbd hm0 hdec⟩

/-! ### Split-share (`applyThreadQ ... q`) counterparts for `walFromSnapR_wpQ` (selected-owner restart port) -/

/-- **Agreement-only borrowed backend resources at `applyThreadQ γA q`** (twin of `realBRAt`,
preserving `realBRAt` untouched). -/
def realBRAtQ (γA : ApplyNames) (q : Qp) (d : mvcc.KBReal) (W Pk : IProp GF) (k : w64) (Lk : TLink GF)
    (_γd : GName) (be : GoInterface) (D : backend.Data)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(⌜be = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
      bootBackendDataR γA D ∧ γA.m0.1 = Skel.metaIdx D ∧ (k = γA.m0.1 ∨ k = W64 0) ∧
      membership.membersDecode (backend.rbData d.P D) ∧
      d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI⌝ ∗
    inv applyN (consInv γA TRow.triv Lk) ∗
    backend.isBackend d.γB d.P W Pk d.be Pr ∗
    metaSlot d.γB d.P d.be ∗
    backend.rbOwnIn d.γB membership.memberBkts (backend.rbData d.P D) ∗
    backend.rbClaimToks d.γB d.P membership.memberBkts ∗
    applyThreadQ γA q ⟨k, γA.m0.1, W64 0, false⟩ ∗
    ciRaftTerm γA.ci (W64 0))

/-- **Agreement-only persistent pre-`SetRaftTerm` meta-read capability at `bootMetaAtRT0Q γA`**. -/
def realMRAtQ (γA : ApplyNames) (d : mvcc.KBReal)
    (_γd : GName) (be : GoInterface) (_D : backend.Data) : IProp GF :=
  bootMetaAtRT0Q γA d.γB d.P d.be be

instance realMRAtQ_persistent (γA : ApplyNames) (d : mvcc.KBReal) (γd : GName)
    (be : GoInterface) (D : backend.Data) :
    Persistent (realMRAtQ (GF := GF) γA d γd be D) := by
  unfold realMRAtQ; infer_instance

/-- **`Robust.mrReadTx.law` over `realBRAtQ` and `realMRAtQ`** (agreement-only, works at any `q : Qp`). -/
theorem mrReadTx_realAtQ (γA : ApplyNames) (q : Qp) (d : mvcc.KBReal) (W Pk : IProp GF) (k : w64) (Lk : TLink GF)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) :
    Robust.mrReadTx.law (GF := GF) (fun γd be D => realBRAtQ γA q d W Pk k Lk γd be D Pr) (realMRAtQ γA d) := by
  constructor
  · intro γd be D
    iintro HBR
    iunfold realBRAtQ at HBR
    icases HBR with ⟨%Hp, #Hcons, #HB, Hslot, Hrb, Hcl, Hthr, Hrt⟩
    isplitl [Hslot Hrb Hcl Hthr Hrt]
    · dsimp only; iunfold realBRAtQ
      iframe Hcons HB Hslot Hrb Hcl Hthr Hrt
      ipureintro; exact Hp
    · ipureintro
      exact ⟨⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty, #d.be⟩, Hp.1⟩
  · intro γd bi D
    iintro %Φ ⟨HBR, #HMR⟩ HΦ
    iunfold realBRAtQ at HBR
    icases HBR with ⟨%Hp, #Hcons, #HB, Hslot, Hrb, Hcl, Hthr, Hrt⟩
    obtain ⟨Hbe, Hbd, Hm0i, Hk, Hdec, Hm, Hmr⟩ := Hp
    have hbi : interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be =
        GoInterface.ok bi := Hbe.symm
    have hwin : bootWinSt γA ⟨k, γA.m0.1, W64 0, false⟩ := ⟨rfl, Hk.symm⟩
    have hm0eq : γA.m0 = (Skel.metaIdx D, metaTermOf D) := m0_eq_of_metaIs Hbd.1 Hm0i
    iunfold realMRAtQ at HMR
    ihave #HMR' := HMR
    iunfold bootMetaAtRT0Q at HMR'
    icases HMR' with ⟨%Hb0, #HMa⟩
    ihave #Hmb := HMa $$ %q %(⟨k, γA.m0.1, W64 0, false⟩ : ApplyState) %hwin
    iunfold isMetaBackendRL at Hmb
    icases Hmb with ⟨%bi', %Hbi', #HR⟩
    obtain rfl : bi = bi' := by
      have h := Hb0.trans Hbi'
      injection h
    wp_apply HR as %rt #Htx
    ihave #HtxF := metaReadTxR_frame rt (⊤ \ ↑applyN) (pureMeta γA.m0)
      iprop(iprop(metaSlot d.γB d.P d.be ∗ ciRaftTerm γA.ci (W64 0)) ∗ applyThreadQ γA q ⟨k, γA.m0.1, W64 0, false⟩)
      iprop(backend.rbOwnIn d.γB membership.memberBkts (backend.rbData d.P D) ∗
        backend.rbClaimToks d.γB d.P membership.memberBkts)
      (fun x => iprop(⌜x = γA.ph.rk0⌝)) $$ Htx
    ihave #HtxBR : metaReadTxR rt (⊤ \ ↑applyN) (pureMeta γA.m0)
        (realBRAtQ γA q d W Pk k Lk γd (GoInterface.ok bi) D Pr) (fun x => iprop(⌜x = γA.ph.rk0⌝)) $$ []
    · iunfold metaReadTxR at HtxF
      iunfold metaReadTxR
      iintro !> %Ψ !> HBR0 HΨ
      iunfold realBRAtQ at HBR0
      icases HBR0 with ⟨-, -, -, Hs, Hr, Hc, Ht, Hrt'⟩
      wp_apply HtxF $$ [Hs Hrt' Ht Hr Hc] as ⟨%Tok, HTok, #Hrd, #Hsv, #HrtR, #HRU⟩
      · iframe Hs Hrt' Ht Hr Hc
      iapply HΨ
      iexists Tok
      iframe HTok Hrd Hsv HrtR
      iintro !> %Ψ' !> HTok HΨ'
      wp_apply HRU $$ [$HTok] as ⟨⟨⟨Hs, Hrt'⟩, Ht⟩, ⟨Hr, Hc⟩⟩
      iapply HΨ'
      iunfold realBRAtQ
      iframe Hcons HB Hs Hr Hc Ht Hrt'
      ipureintro; exact ⟨Hbe, Hbd, Hm0i, Hk, Hdec, Hm, Hmr⟩
    iapply HΦ
    isplitl [Hslot Hrb Hcl Hthr Hrt]
    · dsimp only; iunfold realBRAtQ
      iframe Hcons HB Hslot Hrb Hcl Hthr Hrt
      ipureintro; exact ⟨Hbe, Hbd, Hm0i, Hk, Hdec, Hm, Hmr⟩
    isplitr
    · iunfold realMRAtQ; iexact HMR
    iexists (⊤ \ ↑applyN), (pureMeta γA.m0), (fun x => iprop(⌜x = γA.ph.rk0⌝))
    iframe HtxBR
    isplitr
    · iintro !>
      iapply fupd_mask_intro (show (⊤ \ ↑applyN) ⊆ (⊤ : CoPset) from fun _ _ => CoPset.mem_full)
      iintro Hcl'
      iexists γA.m0
      isplitr; · ipureintro; rfl
      isplitr; · ipureintro; exact hm0eq
      iintro -
      imod Hcl' with -
      imodintro; itrivial
    · iintro !> %x %hx
      ipureintro; rw [hx]; exact Hbd.2.symm

/-- **`Robust.bcsBuild.law` over `realBRAtQ`** (frames `applyThreadQ γA q` untouched). -/
theorem bcsBuild_realAtQ [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hC : bcsSlotCallees (GF := GF) (hG := hG))
    (γA : ApplyNames) (q : Qp) (d : mvcc.KBReal) (W Pk : IProp GF) (k : w64) (Lk : TLink GF)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) :
    Robust.bcsBuild.law (GF := GF) (fun γd be D => realBRAtQ γA q d W Pk k Lk γd be D Pr) := by
  intro γd bi D lg
  iintro %Φ ⟨#Hpkg, %Hlgnn, HBR⟩ HΦ
  iunfold realBRAtQ at HBR
  icases HBR with ⟨%Hp, #Hcons, #HB, Hslot, Hrb, Hcl, Hthr, Hrt⟩
  obtain ⟨Hbe, Hbd, Hm0i, Hk, Hdec, Hm, Hmr⟩ := Hp
  iunfold metaSlot at Hslot
  icases Hslot with ⟨Hrd, Ho⟩
  have hDm : (D.lookup go!"members").getD ∅ = ((backend.rbData d.P D).lookup go!"members").getD ∅ := by
    rw [backend.rbData_lookup, ite_eq_left (schema.kb_RB d go!"members" (by decide))]
  rw [Hbe]
  wp_apply (buildConfStateFromV3store.wp_proofSlot hC.hNMB hC.hRT hC.hRL hC.hRU hC.hFE hC.hURM hC.hP
      hC.hID hC.hName hC.hSafe lg d W Pk backend.rdOpen D (backend.rbData d.P D) Hdec hDm Hm Hmr Pr)
    $$ [Hrd Ho Hcl Hrb] as %cs ⟨Hrd, Ho, Hcl, Hrb, Hpost⟩
  · iframe Hrd Ho Hcl Hrb HB
    ipureintro; exact Hlgnn
  iapply HΦ
  iframe Hpost
  dsimp only; iunfold realBRAtQ
  iframe Hcons HB Hrb Hcl Hthr Hrt
  isplitr
  · ipureintro; exact ⟨rfl, Hbd, Hm0i, Hk, Hdec, Hm, Hmr⟩
  · iunfold metaSlot; iframe Hrd Ho

/-- **Borrowing `realBRAtQ` out of `bootBackendRowsRXQ ∗ bootBackendNewIn` and returning it intact**. -/
theorem borrowBR_realAtQ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (cl : Cluster) (N : Nat) (γd : GName) (bk : bootstrappedBackend) (γA : ApplyNames) (q : Qp) (cil : Loc)
    (d : mvcc.KBReal) (Dn : backend.Data) (tg : Option Fs.Ino) (Hp : IProp GF) (Lk : TLink GF) {rd : Bool}
    (Ir : backend.BNames → IProp GF)
    (hbd : bootBackendDataR γA Dn) (hm0 : γA.m0.1 = Skel.metaIdx Dn)
    (hdec : membership.membersDecode (backend.rbData d.P Dn))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) :
    bootBackendRowsRXQ (GF := GF) cfg bk γA q cil d cl Hp Lk rd ∗
        bootBackendNewIn cl N γA d Dn tg (Ir := Ir) (Pr := Pr) (Hk := Hk) ⊢
      ∃ k : w64,
        realBRAtQ γA q d (mvcc.api.mvccW d.gx)
          (batchLockInv γA (metaTMR cl γA.ph d.γB d.P (Ir d.γB))) k Lk γd bk.be' Dn Pr ∗
        (realBRAtQ γA q d (mvcc.api.mvccW d.gx)
            (batchLockInv γA (metaTMR cl γA.ph d.γB d.P (Ir d.γB))) k Lk γd bk.be' Dn Pr -∗
          bootBackendRowsRXQ cfg bk γA q cil d cl Hp Lk rd ∗
          bootBackendNewIn cl N γA d Dn tg (Ir := Ir) (Pr := Pr) (Hk := Hk)) := by
  iintro ⟨Hrows, Hnew⟩
  iunfold bootBackendRowsRXQ at Hrows
  iNamed Hrows
  icases Hthr with ⟨%k, Hat, %hk, #Hsup⟩
  iunfold bootBackendNewIn at Hnew
  icases Hnew with ⟨Hn, Hcm, Hck⟩
  iunfold bootNewPostIn at Hn
  icases Hn with ⟨#HB, #HSC, HK, HV, HH, HRB, HRd, HDl, HFk, HSr, HClo, HOk⟩
  iunfold bootLeft at HK
  icases HK with ⟨Hwb, HO⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HRd with ⟨HRd, Hrd1⟩
  icases (backend.bOpen_one_shares d.γB).1 $$ HO with ⟨HOh, HOs⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HOs with ⟨HOs, HO1⟩
  icases (backend.rbOwnIn_split_compl d.γB membership.memberBkts (backend.rbData d.P Dn)).1 $$ HRB
    with ⟨HRBm, HRBo⟩
  have Hbe1 := Hbe.1
  have HbeM := Hbe.2.2.2.2.2.2.2.2.2.2.2.1
  have HbeR := Hbe.2.2.2.2.2.2.2.2.2.2.2.2.1
  ihave #HBp := backend.isBackendS_isBackend d.γB d.P _ _ _ _ d.be Pr $$ HB
  iexists k
  isplitl [Hrd1 HO1 HRBm Hcm Hat Hrt]
  · iunfold realBRAtQ
    iframe Hcons HBp HRBm Hcm Hat Hrt
    isplitr
    · ipureintro; exact ⟨Hbe1, hbd, hm0, hk, hdec, HbeM, HbeR⟩
    · iunfold metaSlot; iframe Hrd1 HO1
  · iintro HBR
    iunfold realBRAtQ at HBR
    icases HBR with ⟨-, -, -, Hslot, HRBm, Hcm, Hat, Hrt⟩
    iunfold metaSlot at Hslot
    icases Hslot with ⟨Hrd1, HO1⟩
    ihave HRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HRd Hrd1]
    · iframe HRd Hrd1
    ihave HOs := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HOs HO1]
    · iframe HOs HO1
    ihave HO := (backend.bOpen_one_shares d.γB).2 $$ [HOh HOs]
    · iframe HOh HOs
    ihave HRB := (backend.rbOwnIn_split_compl d.γB membership.memberBkts (backend.rbData d.P Dn)).2 $$ [HRBm HRBo]
    · iframe HRBm HRBo
    isplitl [Hat Happ Hown Hrt HmetaB Hlate Hpath]
    · iunfold bootBackendRowsRXQ
      iframe Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hcons Hbh HbootM HbootRT0 HmetaSnap HhkAt Hbfile
      isplitr; · ipureintro; exact Hci
      isplitl [Hat]
      · iexists k; iframe Hat Hsup; ipureintro; exact hk
      ipureintro; exact ⟨HγB, Hbe⟩
    · iunfold bootBackendNewIn
      iframe Hcm Hck
      iunfold bootNewPostIn
      iframe HB HSC HV HH HRB HRd HDl HFk HSr HClo HOk
      iunfold bootLeft
      iframe Hwb HO

/-! ### Saved-CI + generic lock-predicate `TM` counterparts for `walFromSnapR_wpQS` -/

/-- Generic `bootBackendNewIn` parameterized over lock-data predicate `TM` (with `Q`, `Pr`, `Hk`). -/
def bootBackendNewInQTM (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data) (tg : Option Fs.Ino)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(bootNewPostIn d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D tg
      (fun _ => Pr) (fun _ => Hk) ∗
    backend.rbClaimToks d.γB d.P membership.memberBkts ∗
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (claimOfP d.P D))

/-- Converting `bootBackendNewInMSelTM` (from `bootstrapBackend.specVseSelTM`) into `bootBackendNewInQTM`. -/
theorem bootBackendNewInQTM_of_MSelTM
    [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data) (tg : Option Fs.Ino)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) :
    bootBackendNewInMSelTM (GF := GF) TM N γA d D tg Ir Q Pr Hk ⊢
      bootBackendNewInQTM TM N γA d D tg Ir Q Pr Hk := by
  iintro H
  iunfold bootBackendNewInMSelTM at H
  icases H with ⟨Hnk, Hck⟩
  iunfold bootBackendNewInQTM
  iframe Hck
  iapply (newPostKMIn_to_bootNewPostIn (Pr := fun _ => Pr) (Hk := fun _ => Hk)) $$ Hnk

/-- **Borrowing `realBRAtQ` out of `bootBackendRowsRXQS ∗ bootBackendNewInQTM` and returning it intact**
(generic in `gBoot` and lock-data predicate `TM`). -/
theorem borrowBR_realAtQS (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (cl : Cluster) (gBoot : GName)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (N : Nat) (γd : GName) (bk : bootstrappedBackend) (γA : ApplyNames) (q : Qp) (cil : Loc)
    (d : mvcc.KBReal) (Dn : backend.Data) (tg : Option Fs.Ino) (Hp : IProp GF) (Lk : TLink GF) {rd : Bool}
    (Ir : backend.BNames → IProp GF)
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (hbd : bootBackendDataR γA Dn) (hm0 : γA.m0.1 = Skel.metaIdx Dn)
    (hdec : membership.membersDecode (backend.rbData d.P Dn))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) :
    bootBackendRowsRXQS (GF := GF) cfg bk gBoot TM γA q cil d cl Hp Lk rd ∗
        bootBackendNewInQTM TM N γA d Dn tg (Ir := Ir) (Q := Q) (Pr := Pr) (Hk := Hk) ⊢
      ∃ k : w64,
        realBRAtQ γA q d (mvcc.api.mvccW d.gx)
          (batchLockInv γA (TM γA.ph d.γB d.P (Ir d.γB) (Q d.γB))) k Lk γd bk.be' Dn Pr ∗
        (realBRAtQ γA q d (mvcc.api.mvccW d.gx)
            (batchLockInv γA (TM γA.ph d.γB d.P (Ir d.γB) (Q d.γB))) k Lk γd bk.be' Dn Pr -∗
          bootBackendRowsRXQS cfg bk gBoot TM γA q cil d cl Hp Lk rd ∗
          bootBackendNewInQTM TM N γA d Dn tg (Ir := Ir) (Q := Q) (Pr := Pr) (Hk := Hk)) := by
  iintro ⟨Hrows, Hnew⟩
  iunfold bootBackendRowsRXQS at Hrows
  iNamed Hrows
  icases Hthr with ⟨%k, Hat, %hk, #Hsup⟩
  iunfold bootBackendNewInQTM at Hnew
  icases Hnew with ⟨Hn, Hcm, Hck⟩
  iunfold bootNewPostIn at Hn
  icases Hn with ⟨#HB, #HSC, HK, HV, HH, HRB, HRd, HDl, HFk, HSr, HClo, HOk⟩
  iunfold bootLeft at HK
  icases HK with ⟨Hwb, HO⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HRd with ⟨HRd, Hrd1⟩
  icases (backend.bOpen_one_shares d.γB).1 $$ HO with ⟨HOh, HOs⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HOs with ⟨HOs, HO1⟩
  icases (backend.rbOwnIn_split_compl d.γB membership.memberBkts (backend.rbData d.P Dn)).1 $$ HRB
    with ⟨HRBm, HRBo⟩
  have Hbe1 := Hbe.1
  have HbeM := Hbe.2.2.2.2.2.2.2.2.2.2.2.1
  have HbeR := Hbe.2.2.2.2.2.2.2.2.2.2.2.2.1
  ihave #HBp := backend.isBackendS_isBackend d.γB d.P _ _ _ _ d.be Pr $$ HB
  iexists k
  isplitl [Hrd1 HO1 HRBm Hcm Hat Hrt]
  · iunfold realBRAtQ
    iframe Hcons HBp HRBm Hcm Hat Hrt
    isplitr
    · ipureintro; exact ⟨Hbe1, hbd, hm0, hk, hdec, HbeM, HbeR⟩
    · iunfold metaSlot; iframe Hrd1 HO1
  · iintro HBR
    iunfold realBRAtQ at HBR
    icases HBR with ⟨-, -, -, Hslot, HRBm, Hcm, Hat, Hrt⟩
    iunfold metaSlot at Hslot
    icases Hslot with ⟨Hrd1, HO1⟩
    ihave HRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HRd Hrd1]
    · iframe HRd Hrd1
    ihave HOs := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HOs HO1]
    · iframe HOs HO1
    ihave HO := (backend.bOpen_one_shares d.γB).2 $$ [HOh HOs]
    · iframe HOh HOs
    ihave HRB := (backend.rbOwnIn_split_compl d.γB membership.memberBkts (backend.rbData d.P Dn)).2 $$ [HRBm HRBo]
    · iframe HRBm HRBo
    isplitl [Hat Happ Hown Hrt HmetaB Hlate Hpath]
    · iunfold bootBackendRowsRXQS
      iframe Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hseal Hcons Hbh HbootM HbootRT0 HmetaSnap HhkAt Hbfile
      isplitr; · ipureintro; exact Hci
      isplitl [Hat]
      · iexists k; iframe Hat Hsup; ipureintro; exact hk
      ipureintro; exact ⟨HγB, Hbe⟩
    · iunfold bootBackendNewInQTM
      iframe Hcm Hck
      iunfold bootNewPostIn
      iframe HB HSC HV HH HRB HRd HDl HFk HSr HClo HOk
      iunfold bootLeft
      iframe Hwb HO

/-- Generic `bootBackendNewM` parameterized over lock-data predicate `TM` (with `Q`, `Pr`, `Hk`). -/
def bootBackendNewMTM (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data) (tg : Option Fs.Ino)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D tg
      (fun _ => Pr) (fun _ => Hk) ∗
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (claimOfP d.P D))

/-- Converting `bootBackendNewInQTM` to `bootBackendNewMTM` (exact TM-generic twin of `bootBackendNewIn_to_M`). -/
theorem bootBackendNewInQTM_to_M
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data) (tg : Option Fs.Ino)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) :
    bootBackendNewInQTM (GF := GF) TM N γA d D tg Ir Q Pr Hk ⊢
      bootBackendNewMTM TM N γA d D tg Ir Q Pr Hk := by
  unfold bootBackendNewInQTM
  iintro ⟨Hn, Hcm, Hck⟩
  iunfold bootBackendNewMTM
  iframe Hck
  iapply (bootNewPostIn_newPostK (Pr := fun _ => Pr) (Hk := fun _ => Hk))
  iframe Hn Hcm

/-- (I-B, I-L, I-S, I-W) **`dataR.bootstrapBackend.specPrQ` at saved-CI (`ciSaved gBoot`), `bootSeal`, and
provenance-indexed lock-data family `TMs`**: exact additive twin of `dataR.bootstrapBackend.specPrQ` returning
`bootBackendRowsRXQS ... gBoot (TMs r)` and `bootBackendNewInQTM (TMs r)`. -/
abbrev dataR.bootstrapBackend.specPrQTM
    (R : ImgR GF) (W : RestartWI GF) (DM : RestartDM GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft)
    (S : GName → GName → IProp GF) (rd : Bool) (q : Qp)
    (TMs : Option Nat → ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (Pr : ReqNames → ApplyNames → GMap GoString backend.BktData → IProp GF)
    (LkP : ReqNames → TLink GF → IProp GF)
    (HkOk : ReqNames → ApplyNames → backend.BParams → (backend.Data → IProp GF) → Prop := fun _ _ _ _ => True)
    (QdAt : ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp GF :=
      fun _ => DM.Qd) : Prop :=
  ∀ (ρo : ReqNames) (N : Nat) (γw γd γf : GName) (Lk : TLink GF) (Ir : backend.BNames → IProp GF),
  N + 7 + bootWB ≤ backend.wbInit →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      ⌜bootCfgOk cfg⌝ ∗ (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos γ.cl ∗ ⌜RestartTmp.kvPin γ ρo.rd.kv⌝ ∗
      □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗ □ kvInv ⟨γ, [], W64 0⟩ ρo.rd.kv ∗ £ 8 ∗
      S γd γf ∗ R.CodeW hG.goose_localGS γw γf ∗ W.sdAt γw γd γf ∗ memberReceipt R hG.goose_localGS γw γd ∗
      Lk.B ∗ □ LkP ρo Lk ∗ □ (∀ γB : backend.BNames, Ir γB) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨
      (⌜err = GoInterface.nil⌝ ∗ R.CodeW hG.goose_localGS γw γf ∗
        ∃ (gBoot : GName) (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal)
          (Dn : backend.Data) (i : Fs.Ino) (r : Option Nat) (so : Option SnapC) (A : List EntryModel) (u : Bool)
          (Hk : backend.Data → IProp GF),
          bkl ↦ bk ∗ ⌜bk.beExist' = true ∧ bootBackendDataR γA Dn ∧ γA.m0.1 = Skel.metaIdx Dn⌝ ∗
          snapOptCC bk.snapshot' (DFrac.own 1) so ∗ ⌜recoveredSnapShape so⌝ ∗
          □ (W.newestR γw (snapPairOf (so.map SnapC.model)) ∨ W.tornR γw) ∗
          ⌜uint.nat (snapPairOf (so.map SnapC.model)).1 ≤ uint.nat (Skel.metaIdx Dn)⌝ ∗
          backend.wbTok d.γB ∗
          bootBackendRowsRXQS cfg bk gBoot (TMs r) γA q cil d γ.cl
            (∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J) (Lk := Lk)
            (rd := rd) ∗
          bootBackendNewInQTM (TMs r) N γA d Dn (some i) (Ir := Ir) (Pr := Pr ρo γA) (Hk := Hk) ∗
          ⌜HkOk ρo γA d.P Hk⌝ ∗
          □ RestartTmp.dbCert γ r Dn ∗ (□ ∀ j, ⌜r = some j⌝ → R.WLb hG.goose_localGS γf j ∨ ImgR.NRB R hG.goose_localGS γf) ∗
          □ R.SD hG.goose_localGS γd γf (uint.nat (Skel.metaIdx Dn)) ∗
          bootMetaAtRT0Q γA d.γB d.P d.be bk.be' ∗
          ⌜uint.nat (Skel.metaIdx Dn) = A.length ∧
            imageRestAtOn ρo.rd.kv γ.boot (Skel.metaIdx Dn) A A Dn ∧ imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
            (claimNum (backend.dget Dn go_etcd_io.etcd.server.v3.storage.schema.metaName
              go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A ∧ mvcc.svKeyOk Dn) ∧
            (∀ f, ((restModelAt (W64 0) γ.boot (min (uint.nat (Skel.metaIdx Dn)) γ.boot.length) A).mem.lookup f).map
                apply.MemberM.peerURLs =
              ((memBoot (γ.boot.take (min (uint.nat (Skel.metaIdx Dn)) γ.boot.length))).lookup f).map
                apply.MemberM.peerURLs) ∧
            membership.allVoters (restModelAt (W64 0) γ.boot (min (uint.nat (Skel.metaIdx Dn)) γ.boot.length) A).mem ∧
            clusterVerLogOk A ∧
            membership.clusterImageOk (restModel (W64 0) γ.boot A).bk
              (restModelAt (W64 0) γ.boot (min (uint.nat (Skel.metaIdx Dn)) γ.boot.length) A).mem ∧
            (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
              ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs)⌝ ∗
          srvRLogLb ⟨γ, [], W64 0⟩ A ∗ mvcc.api.mvccImage Dn (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u ∗
          (⌜Skel.metaIdx Dn = W64 0⌝ ∨ srvCIPair γ.cl (Skel.metaIdx Dn) (metaTermOf Dn)) ∗
          (∃ mb : Membership, confAt γ.cl (uint.nat (Skel.metaIdx Dn)) mb ∗ confRowW γ.cl (Skel.metaIdx Dn) Dn mb) ∗
          QdAt γA γd γf d.γB i Dn) }}

/-- **Restart walk hypotheses at saved-CI (`ciSaved gBoot`), `bootSeal`, and provenance-indexed `TMs`**
(exact additive twin of `RestartHypsPrQ` using `dataR.bootstrapBackend.specPrQTM`). -/
structure RestartHypsPrQTM [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
    (R : ImgR GF) (W : RestartWI GF) (DM : RestartDM GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF) (CU : Robust.WalAbs → w64 → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64) (rd : Bool) (q : Qp)
    (TMs : Option Nat → ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (Pr : ReqNames → ApplyNames → GMap GoString backend.BktData → IProp GF)
    (LkP : ReqNames → TLink GF → IProp GF)
    (HkOk : ReqNames → ApplyNames → backend.BParams → (backend.Data → IProp GF) → Prop := fun _ _ _ _ => True)
    (QdAt : ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp GF :=
      fun _ => DM.Qd) : Prop where
  wExist : walR.Exist.spec R cfg
  wUnsaved : walR.Unsaved.spec R cfg
  wDirW : walR.dirW.spec R cfg
  wOpen : walR.open.spec R W cfg
  wToC : walR.toC.law R W WOc γ.cl cfg id
  wRows : walR.rows.law W WOc CU cfg id γ.cl
  dDirs : ∃ (M S : GName → GName → IProp GF),
    dataR.touchDir.spec R cfg M ∧ dataR.bootstrapSnapshot.spec cfg M S ∧
      dataR.bootstrapBackend.specPrQTM R W DM cfg γ S rd q TMs Pr LkP HkOk QdAt
  dProbe : ∀ γA, dataR.memberWritable.spec { DM with Qd := QdAt γA } cfg
  dSnapDir : ∀ (γA : ApplyNames) (γd γf : GName) (γB : backend.BNames) (i : Fs.Ino) (D : backend.Data),
    QdAt γA γd γf γB i D ⊢ QdAt γA γd γf γB i D ∗
      ∃ γs : GName, ⌜γ.snapLoc id = some γs⌝ ∗
        snapDirInvH (config.snapDirOf cfg.DataDir') γs (srvImageM γ) (DM.Rm γd γf)

end realW68

end Skel
end etcd_dist
end EtcdGrove
end Perennial
