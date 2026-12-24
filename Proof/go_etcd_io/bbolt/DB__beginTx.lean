/-
`DB.beginTx` (bbolt, internal to U5 of `notes/bbolt-proof-plan.md`; design §3.11 "Reader begin",
§3.13 `Begin(false)`): a read transaction on a reader-token pair borrowed from the pool for the
caller's `levelTok K.B.lvl`, under `metalock` and `mmaplock`'s read lock. Errors: the database closed
(`ErrDatabaseNotOpen`) or unmapped after a failed remap (`ErrInvalidMapping`), the pair given back.
Otherwise as `DB.beginTx_s`, and the client's read update fires at the meta copy (`metalock` held:
the committed state `C` is the one copied).
-/
module

public import Spec.go_etcd_io.bbolt.DB__beginTx_s
public import Spec.go_etcd_io.bbolt.internal.common.Meta__Txid
public import Spec.go_etcd_io.bbolt.internal.freelist.Interface__AddReadonlyTXID
public import Proof.go_etcd_io.bbolt.Txn.Init
public import Proof.go_etcd_io.bbolt.Txn.Txs
public import Proof.go_etcd_io.bbolt.Txn.RdReg
public import Proof.go_etcd_io.bbolt.Txn.RdInit
public import Proof.go_etcd_io.bbolt.Txn.Begin
public import Proof.go_etcd_io.bbolt.Txn.BeginErrSpec
public import Perennial.Proof.sync.Results
public import Perennial.Proof.sync.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- **`db.beginTx()` of a pool-loan reader** (`Begin(false)`): the caller's `levelTok K.B.lvl` lends a
reader-token pair from the pool; the read update commits at the meta copy, at the committed data
`treeData C` the reader sees and its version `C.txid`, whose synced mark `metalock`'s resource holds
(B9: the fork's F1 fix); or an error (`beginErr`), the token and the update back. -/
abbrev DB.beginTx.spec : Prop :=
  ∀ (g nc : Bool) (K : BC) (Q : Data × Nat → IProp GF),
  {{ K.full (GF := GF) ∗ levelTok K.B.lvl ∗ readGuard K.B g ∗
      ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), boltStateVDef K.B q D ν }> @ ⊤ \ ↑K.N, ∅
        <{ boltStateVDef K.B q D ν, COMM Q' (D, ν) }>)) Q }}
    (App (Val (K.db @!! go.GoType.PointerType DB.ty @!! go!"beginTx")) (Val #()))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = interface.nil⌝ ∗ readGuard K.B g ∗ ∃ (b : Loc) (C : CommitSt),
        rdTxK K tx PairSrc.loan 1 (TxView.ro (treeData C)) (View.ofC b C) ∗ Q (treeData C, C.txid) ∗
        syncedB K.B C.txid) ∨
      (⌜tx = null ∧ g = false⌝ ∗ beginErr err ∗ levelTok K.B.lvl ∗
        ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), boltStateVDef K.B q D ν }> @ ⊤ \ ↑K.N, ∅
          <{ boltStateVDef K.B q D ν, COMM Q' (D, ν) }>)) Q) }}

end spec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

private instance BC_full_persistent_bt (K : BC) : Persistent (K.full (GF := GF)) := by
  unfold BC.full isBoltP; infer_instance

private instance BC_core_persistent_bt (K : BC) : Persistent (K.core (GF := GF)) := by
  unfold BC.core; infer_instance

omit package_sem in
/-- The idle writer owns the other half of the opened field and agrees
on the mapping with the reader. The closer and the whole writer right
exclude every other state of the slot. -/
private theorem readGuard_check (K : BC) (g op : Bool) (q : Qp) (ms : MapSt) :
    inv (wrN K.N) (wrSlot (GF := GF) K.B K.db K.p K.sp K.t0) ∗ readGuard K.B g ∗
      K.db.[DB, go!"opened"] ↦{DFrac.own (1 : Qp).half} op ∗ ghostVar K.B.map q ms ⊢
    |={⊤}=> readGuard K.B g ∗ K.db.[DB, go!"opened"] ↦{DFrac.own (1 : Qp).half} op ∗
      ghostVar K.B.map q ms ∗ ⌜g = true → op = true ∧ ms ≠ none⌝ := by
  iintro ⟨#Hinv, HG, Hop, Hm⟩
  by_cases h : g = true → op = true ∧ ms ≠ none
  · imodintro; iframe HG Hop Hm; ipureintro; exact h
  have hg : g = true := by cases g <;> simp_all
  subst hg
  isimp only [readGuard, ↓reduceIte] at HG
  iunfold boltWrDef at HG
  iunfold boltWrK at HG
  iunfold boltWmK at HG
  icases HG with ⟨Hclo, ⟨%k, Hf, -⟩, %l, Hfm, %hl⟩
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, -⟩
  unfold wrSlot
  icases Hi with ⟨%n, %L, -, >HaM, Hs⟩
  icases Hs with (Hid | >Hpd | >Hhd | >Hcl | >Hsy)
  · unfold wrIdle
    imod later_exists_except0 $$ Hid with ⟨%w, Hid⟩
    icases Hid with ⟨Hw, -, -, -, >%Hms⟩
    unfold wdbOwn wdbCore wdbCoreG
    icases Hw with ⟨⟨-, -, >Hmw, -, -, -, >Hopw, -⟩, -⟩
    icombine Hop Hopw gives %ho
    icombine Hm Hmw gives %hm
    icombine HaM Hfm gives %hv
    exfalso
    apply h
    intro _
    exact ⟨ho, by rw [hm.2]; exact Hms (by rw [FracAuth.agree hv]; exact hl rfl)⟩
  · unfold wrPend
    icases Hpd with ⟨%q', %k', Hf', -⟩
    iexfalso; iapply wr_frag_excl K.B.wr q' k k' $$ [Hf Hf']; iframe
  · unfold wrHeld
    icases Hhd with ⟨%tx, %r, %q', %k', %y, -, Hf', -⟩
    iexfalso; iapply wr_frag_excl K.B.wr q' k k' $$ [Hf Hf']; iframe
  · unfold wrClosed
    icases Hcl with ⟨-, Hc', -⟩
    iexfalso; iapply wr_clo_excl_q K.B _ $$ [Hc' Hclo]; iframe
  · unfold wrSync
    icases Hsy with ⟨%k', -, Hc', -⟩
    iexfalso; iapply wr_clo_excl_q K.B _ $$ [Hc' Hclo]; iframe

theorem DB.beginTx.wp_proof (wp_meta : DB.meta.spec (GF := GF) (hG := hG))
    (wp_Copy : internal.common.Meta.Copy.spec (GF := GF) (hG := hG))
    (wp_RootBucket : internal.common.Meta.RootBucket.spec (GF := GF) (hG := hG))
    (wp_IncTxid : internal.common.Meta.IncTxid.spec (GF := GF) (hG := hG))
    (wp_Txid : internal.common.Meta.Txid.spec (GF := GF) (hG := hG))
    (wp_AddRO : internal.freelist.Interface.AddReadonlyTXID.spec (GF := GF) (hG := hG)) :
    DB.beginTx.spec (GF := GF) (hG := hG) := by
  intro g nc K Q
  wp_start as ⟨#Hfull, Htt, HG, Hau⟩
  ihave #Hcore : K.core $$ []
  · unfold BC.full BC.core isBoltP; icases Hfull with ⟨$, -⟩
  ihave #Hpool : threadPool.isThreadPoolL (poolN K.N) K.B.lvl K.B.pool (rdPair K.B K.db K.sp) $$ []
  · unfold BC.full isBoltP; icases Hfull with ⟨-, -, $, -⟩
  ihave #Hshot : opnShot K.B $$ []
  · unfold BC.full isBoltP; icases Hfull with ⟨-, -, -, $, -⟩
  ihave #Hcore' : isBoltCoreP K.B K.N K.db K.p K.sp K.t0 $$ []
  · unfold BC.core; iexact Hcore
  unfold isBoltCoreP
  icases Hcore' with ⟨#Hdbl, #Ht0, %Ht0, #Hpkg, #Hos, #Hfix, ⟨%γHml, #Hml⟩, #Hmm, #Hsl, #Hpi, #Hti, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hep : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.errors $$ []
  · iPkgInit
  ihave #Hei : (go_etcd_io.bbolt.errors.bboltErrorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hep
  unfold go_etcd_io.bbolt.errors.bboltErrorsInit go_etcd_io.bbolt.errors.bboltErrorsVars
  icases Hei with ⟨%_, #-, %_, #H0, -, #H2, -⟩
  unfold go_etcd_io.bbolt.errors.bboltErrVar
  icases H0 with ⟨%eNO0, #HNO, -⟩
  icases H2 with ⟨%eIM0, #HIM, -⟩
  have HNOn : GoInterface.ok eNO0 ≠ GoInterface.nil := by simp
  have HIMn : GoInterface.ok eIM0 ≠ GoInterface.nil := by simp
  -- the pair borrowed from the pool
  iapply fupd_wp
  imod threadPool.borrowL (poolN K.N) K.B.lvl K.B.pool (rdPair K.B K.db K.sp) ⊤ (fun _ _ => CoPset.mem_full)
    $$ [Hpool Htt] with ⟨Hpair, Hloan⟩
  · iframe #; iframe
  imodintro
  wp_auto
  iunfold rdPair at Hpair
  icases Hpair with ⟨Hmtok, Hstok⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hsync $Hml] as ⟨Hlk, HR⟩
  wp_apply sync.RWMutex.wp_RLock $$ [$Hsync $Hmtok] as ⟨Hrl, HP⟩
  iunfold metaR at HR
  icases HR with ⟨%C, %F, %cl, %fli, %wa, Hcur', Hst', Hcls, Hop', Hfl', Hwa, Hmlk, Hfa, Hro, #Hrcm, #Hsyn, %Hok, %HF⟩
  iunfold Pm at HP
  icases HP with ⟨%ms, Hmap', Hmf, Hmt, Hpf⟩
  ihave #Hslot : inv (wrN K.N) (wrSlot K.B K.db K.p K.sp K.t0) $$ []
  · unfold BC.full isBoltP; icases Hfull with ⟨-, -, -, -, $⟩
  iapply fupd_wp
  imod readGuard_check K g (!cl) _ ms $$ [Hslot HG Hop' Hmap'] with ⟨HG, Hop', Hmap', %hGd⟩
  · iframe #; iframe
  imodintro
  cases cl
  rotate_left
  · -- closed: `ErrDatabaseNotOpen`
    wp_auto
    wp_apply sync.RWMutex.wp_RUnlock $$ [$Hsync $Hrl Hmap' Hmf Hmt Hpf] as Hmtok
    · iunfold Pm; iexists ms; iframe
    iapply fupd_wp
    imod threadPool.giveBackL (poolN K.N) K.B.lvl K.B.pool (rdPair K.B K.db K.sp) ⊤ (fun _ _ => CoPset.mem_full)
      $$ [Hpool Hloan Hmtok Hstok] with Htt
    · iframe #; iframe; iunfold rdPair; iframe
    imodintro
    wp_apply sync.Mutex.wp_Unlock _ _ (metaR K.B K.db K.p) $$ [$Hsync $Hml $Hlk Hcur' Hst' Hcls Hop' Hfl' Hwa Hmlk Hfa Hro]
    · iunfold metaR
      iexists C, F, true, fli, wa
      iframe Hrcm Hsyn
      iframe
      ipureintro; exact ⟨Hok, HF⟩
    iapply HΦ
    iright
    isplitr
    · ipureintro; exact ⟨rfl, by cases g; rfl; exact absurd (hGd rfl).1 (by decide)⟩
    iframe
    unfold beginErr
    isplitr
    · ipureintro; exact HNOn
    ileft; iexact HNO
  obtain ⟨hok, htree, htx1, hhwm⟩ := Hok rfl
  rcases ms with _ | ⟨b, l⟩
  · -- unmapped (a failed remap): `ErrInvalidMapping`
    iunfold mapFields at Hmf
    icases Hmf with ⟨Hdr, Hd, Hm0, Hm1⟩
    wp_auto
    wp_apply sync.RWMutex.wp_RUnlock $$ [$Hsync $Hrl Hmap' Hdr Hd Hm0 Hm1 Hmt Hpf] as Hmtok
    · iunfold Pm; iexists none; iframe; simp only [mapFields]; iframe
    iapply fupd_wp
    imod threadPool.giveBackL (poolN K.N) K.B.lvl K.B.pool (rdPair K.B K.db K.sp) ⊤ (fun _ _ => CoPset.mem_full)
      $$ [Hpool Hloan Hmtok Hstok] with Htt
    · iframe #; iframe; iunfold rdPair; iframe
    imodintro
    wp_apply sync.Mutex.wp_Unlock _ _ (metaR K.B K.db K.p) $$ [$Hsync $Hml $Hlk Hcur' Hst' Hcls Hop' Hfl' Hwa Hmlk Hfa Hro]
    · iunfold metaR
      iexists C, F, false, fli, wa
      iframe Hrcm Hsyn
      iframe
      ipureintro; exact ⟨Hok, HF⟩
    iapply HΦ
    iright
    isplitr
    · ipureintro; exact ⟨rfl, by cases g; rfl; exact absurd rfl (hGd rfl).2⟩
    iframe
    unfold beginErr
    isplitr
    · ipureintro; exact HIMn
    iright; ileft; iexact HIM
  iunfold mapFields at Hmf
  icases Hmf with ⟨Hdr, Hd, Hm0, Hm1, %Hb⟩
  have hbn : b ≠ Loc.null := fun e => by subst e; exact absurd Hb.2.1 (Int.lt_irrefl 0)
  wp_auto
  rw [decide_eq_false hbn]
  wp_auto
  icases typedPointsto_not_null_dup _ _ _ $$ «$r0» with ⟨Htx, %Htxn⟩
  iStructNamed Htx
  -- the meta cells, borrowed for `Tx.init`
  ihave ⟨Hmt, Hmt2⟩ := (ghostVar_split_half K.B.mtok sync.rfrac ()).1 $$ Hmt
  imod meta_borrow K.B K.N K.p ⊤ CoPset.subseteq_top C (some (b, l)) $$ [Hpi Hmlk Hmt2 Hcur' Hmap']
    with ⟨Hmc, Hmln, Hcur', Hmap'⟩
  · iframe; iframe #
  ihave Hmf : mapFields K.db (DFrac.own sync.rfrac.half) (some (b, l) : MapSt) $$ [Hdr Hd Hm0 Hm1]
  · simp only [mapFields]; iframe; ipureintro; exact Hb
  wp_apply Tx.init.wp_proof wp_meta wp_Copy wp_RootBucket wp_IncTxid «$r0_ptr» K.db b l C _ _ false _ _ _ _ hok
    $$ [writable db meta' root pages Hmf Hmc] as %m %ibp %bm %nm %pm ⟨Hw, Hdb, Hme, Hrt, Hpg, Hmv, Hib, Hmaps, Hmf, Hmc, %Hmpos⟩
  · iframe
  imod meta_return K.B K.N K.p ⊤ CoPset.subseteq_top C (some (b, l)) $$ [Hpi Hmc Hmln Hcur' Hmap']
    with ⟨Hmlk, Hmt2, Hcur', Hmap'⟩
  · iframe; iframe #
  ihave Hmt := (ghostVar_split_half K.B.mtok sync.rfrac ()).2 $$ [Hmt Hmt2]
  · iframe
  -- the linearization point: the read update commits at the copied state's data
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  imod au_read_fire_nc nc K.B K.N (treeData C) C.txid Q $$ [Hst' Hau] Hnc with ⟨Hnc, Hst', HQ⟩
  · iframe
  imodintro
  iframe Hnc
  -- the reader's key, its txid in `metaR`, its view in the store
  have hC63 : C.txid < 2 ^ 63 := htree.2.2.2.2.2
  have hmvtx : (metaOf (C.slot C.txid)).txid'.toNat = C.txid := hok.2.2.2.2.2.2.1.1
  have htid : (metaOf (C.slot C.txid)).txid' = W64 (C.txid : Int) := by
    apply BitVec.eq_of_toNat_eq; rw [hmvtx]; simp; omega
  obtain ⟨k, hk⟩ := gmap_nat_fresh F
  iunfold fltxAuth at Hfa
  icases Hfa with ⟨Hfa, %o, Ho, -⟩
  imod (ghost_map_insert k (W64 (C.txid : Int)) hk) $$ Hfa with ⟨Hfa, Hfk⟩
  imod store_pages_bound K.B K.N K.p ⊤ CoPset.subseteq_top C b l _ $$ [Hpi Hcur' Hmap']
    with ⟨Hcur', Hmap', %Hpgb⟩
  · iframe; iframe #
  imod store_register K.B K.N K.p ⊤ CoPset.subseteq_top C b l k $$ [Hpi Hcur' Hmap' Hmt Hfk Hshot]
    with ⟨Hcur', Hmap', ⟨%fx, Hrds, %Hfx⟩, Hvc⟩
  · iframe; iframe #
  icases (ghostMapElem_halves (GF := GF) K.B.rds k _).1 $$ Hrds with ⟨Hrds, Hrds2⟩
  ihave Hspr : (∃ o' : Option Nat, ghostVar K.B.spr (1 : Qp).half.half o' ∗
      (opnShot K.B ∨ ⌜sprCl o' (<[k := W64 (C.txid : Int)]> F)⌝)) $$ [Ho]
  · iexists o; iframe Ho; ileft; iexact Hshot
  -- the transaction's names and its registration
  imod rd_names_alloc (GF := GF)
    ((false, (View.ofC b C).data, (View.ofC b C).data, ∅) : TxViewC)
    (TxX.rd (View.ofC b C) (metaOf (C.slot C.txid)) k) (View.ofC b C)
    with ⟨%n, Hv, Hex, Hrbk, Hdone, #Hvw, Hmgt⟩
  ihave ⟨Hv1, Hv2⟩ := (ghostVar_split_half n.v 1 _).1 $$ Hv
  ihave ⟨Hd1, Hd2⟩ := (ghostVar_split_half n.done 1 false).1 $$ Hdone
  imod txs_register K.B K.N K.p K.sp K.t0 ⊤ CoPset.subseteq_top «$r0_ptr»
    ⟨K.db, n, false, .loan, 1⟩ _ $$ [Hti Hdb stats Hv1 Hd1 Hd2 Hrl Hloan Hstok Hrds Hrbk]
    with ⟨#Hreg, Hdb⟩
  · iframe Hti Hdb stats Hd2
    isplitl [Hv1 Hd1 Hrl Hloan Hstok Hrds]
    · iunfold txExcl
      iexists _, (TxX.rd (View.ofC b C) (metaOf (C.slot C.txid)) k)
      iframe Hv1 Hd1
      simp only [↓reduceIte]
      iframe
    · isplitl [Hrbk]
      · iunfold readerHandles
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexists ∅; iexact Hrbk
      · iapply regX_ro; rfl
  simp only [initMeta, Bool.false_eq_true, ↓reduceIte]
  ihave #Hpkc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.internal.common $$ []
  · iPkgInit
  ihave #Hpkf : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.internal.freelist $$ []
  · iPkgInit
  -- `AddReadonlyTXID`, if there is a freelist
  iunfold flRoOpt at Hro
  cases fli
  -- a freelist: `AddReadonlyTXID`
  rename_i i
  simp only [reduceCtorEq, ↓reduceIte]
  icases Hro with ⟨%ro, Hro, %Hperm⟩
  generalize hmvv : metaOf (C.slot C.txid) = mv at htid ⊢
  wp_auto
  wp_apply wp_Txid $$ [Hmv] as Hmv
  · iframe
  wp_apply wp_AddRO (GoInterface.ok i) ro _ $$ [Hro] as Hro
  · iframe
  ihave Hro : flRoOpt (GoInterface.ok i) (<[k := W64 (C.txid : Int)]> F) $$ [Hro]
  · iunfold flRoOpt; simp only [reduceCtorEq, ↓reduceIte]
    iexists _; iframe Hro; ipureintro; rw [htid]; exact ro_insert_perm F k _ ro hk Hperm
  subst hmvv
  rotate_left
  -- no freelist
  simp only [↓reduceIte]
  wp_auto
  ihave Hro : flRoOpt GoInterface.nil (<[k := W64 (C.txid : Int)]> F) $$ []
  · iunfold flRoOpt; simp only [↓reduceIte]; itrivial
  all_goals
    icases Hmaps with %Hnull
    obtain ⟨rfl, rfl, rfl⟩ := Hnull
    ihave Hpf := pmFile_rdxFile K.B K.db _ b l $$ Hpf
    imod rdTxK_intro K «$r0_ptr» .loan n C b l k m ibp hok htree Htxn Hpgb htx1 hhwm fx Hfx
      $$ [Hreg Hpkg Hcore Hv2 Hex Hw managed Hme Hrt Hpg commitHandlers WriteFlag Hdb Hmv Hib
        Hvc Hmap' Hmf Hvw Hrcm Hpf Hrds2 Hmgt] with Hrd
    · iframe; iframe #
      simp only [↓reduceIte]; iexact Hpool
    wp_apply sync.Mutex.wp_Unlock _ _ (metaR K.B K.db K.p) $$ [$Hsync $Hml $Hlk Hcur' Hst' Hcls Hop' Hfl' Hwa Hmlk Hfa Hspr Hro]
    · iunfold metaR
      iexists C, _, false, _, wa
      iframe Hrcm Hsyn
      iunfold fltxAuth
      iframe
      try (isplitl [Hspr]; iexact Hspr)
      ipureintro
      refine ⟨fun _ => ⟨hok, htree, htx1, hhwm⟩, ?_⟩
      intro k' t h'
      by_cases hkk : k = k'
      · subst hkk
        rw [GMap.lookup_insert] at h'
        cases h'
        rw [toNat_W64_of_lt C.txid (by omega)]
        omega
      · rw [GMap.lookup_insert_ne _ _ hkk] at h'
        exact HF k' t h'
    -- the statistics
    iunfold dbFixed at Hfix
    icases Hfix with ⟨-, #Hsp, -⟩
    wp_auto
    by_cases hsp : K.sp = null
    rw [decide_eq_true hsp]
    wp_auto
    rotate_left
    rw [decide_eq_false hsp]
    wp_auto
    wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hsync $Hsl] as ⟨Hsw, HPs⟩
    iunfold Ps at HPs
    simp only [hsp, ↓reduceIte]
    icases HPs with ⟨%st, Hs⟩
    wp_auto
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hsync $Hsw Hs]
    · iunfold Ps; simp only [hsp, ↓reduceIte]; iexists _; iexact Hs
    all_goals
      iapply HΦ
      ileft
      isplitr
      · ipureintro; rfl
      iframe HG
      iexists b, C
      iframe Hsyn
      iframe

end proof

end bbolt
end EtcdGrove
end Perennial
