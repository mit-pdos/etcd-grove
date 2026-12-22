/-
The proof of `(*ClientConn).exitIdleMode()` (`Spec/google_golang_org/grpc/ClientConn__exitIdleMode.lean`)
over the translated model (`models/grpc/model_clientconn.go:158-192`; #81 group D stage 2, 2026-12-03:
until then a trust-boundary axiom, review notes `notes/axiom-review/grpc-exitIdleMode.md`). Lean-first (no
Rocq counterpart). Also the general variant `specCore` (any open or closed connection; c7, 2026-12-04),
`wp_proofCore`, in this module to share `connMu_take`/`connMu_give`.
-/
module

public import Spec.google_golang_org.grpc.ClientConn__exitIdleMode
public import Spec.google_golang_org.grpc.connectivityStateManager__updateState
public import Spec.google_golang_org.grpc.newCCResolverWrapper
public import Spec.google_golang_org.grpc.ccResolverWrapper__update
public import Spec.google_golang_org.grpc.ccResolverWrapper__UpdateState
public import Spec.google_golang_org.grpc.ccResolverWrapper__ParseServiceConfig
public import Spec.google_golang_org.grpc.internal.resolver.passthrough.passthroughBuilder__Build
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Proof.sync.RWMutexGuard
public import Perennial.Spec.errors.New
public import Perennial.Proof.errors.NewVar

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

open google_golang_org.grpc (ClientConn ccResolverWrapper connectivityStateManager)

/-- Two whole points-tos of one pointer cell exclude each other (as `bufio.iface_pointsto_excl`). -/
theorem loc_pointsto_excl (l : Loc) (v1 v2 : Loc) :
    (l ↦ v1 : IProp GF) ∗ l ↦ v2 ⊢ False := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %He
  subst He
  ihave H := (typedPointsto_frac_add (GF := GF) l v1 1 1).2 $$ [H1 H2]
  · iframe
  ihave H := typedPointsto_split l v1 _ $$ H
  have hh : (typedPointstoDef (GF := GF) l v1 (DFrac.own (1 + 1)) : IProp GF) ⊢
      heapPointsto l (DFrac.own (1 + 1)) #v1 := .rfl
  ihave H := hh $$ H
  ihave %Hv := heapPointsto_frac_valid l (1 + 1) #v1 $$ H
  exfalso
  rw [Qp.val_add] at Hv
  have h1 : (1 : Qp).val = 1 := rfl
  rw [h1] at Hv
  grind

/-- `cc.mu`'s writer exchanges the whole of `sc` for the write side (`connMuInv`'s invariant). -/
theorem connMu_take (γ : GrpcConnNames) (conn : Loc) (addrs : List GoString) :
    ⊢ inv (grpcConnMuN γ) iprop(structFieldRef ClientConn go!"sc" conn ↦{DFrac.own 1} null ∨
        connMuW (GF := GF) conn γ addrs) -∗
      structFieldRef ClientConn go!"sc" conn ↦{DFrac.own 1} null ={⊤}=∗ ▷ connMuW conn γ addrs := by
  iintro #Hinv Hsc
  imod inv_acc (E := ⊤) (show ↑(grpcConnMuN γ) ⊆ (⊤ : CoPset) from CoPset.subseteq_top) $$ Hinv
    with ⟨Hi, Hclose⟩
  icases Hi with (>Hsc2 | Hw)
  · iexfalso
    iapply loc_pointsto_excl $$ [Hsc Hsc2]
    iframe
  imod Hclose $$ [Hsc] with -
  · inext; ileft; iexact Hsc
  imodintro
  iexact Hw

/-- `cc.mu`'s writer gives the write side back for the whole of `sc`. -/
theorem connMu_give (γ : GrpcConnNames) (conn : Loc) (addrs : List GoString) :
    ⊢ inv (grpcConnMuN γ) iprop(structFieldRef ClientConn go!"sc" conn ↦{DFrac.own 1} null ∨
        connMuW (GF := GF) conn γ addrs) -∗
      ▷ connMuW conn γ addrs ={⊤}=∗ structFieldRef ClientConn go!"sc" conn ↦{DFrac.own 1} null := by
  iintro #Hinv Hw
  imod inv_acc (E := ⊤) (show ↑(grpcConnMuN γ) ⊆ (⊤ : CoPset) from CoPset.subseteq_top) $$ Hinv
    with ⟨Hi, Hclose⟩
  icases Hi with (>Hsc | Hw2)
  · imod Hclose $$ [Hw] with -
    · inext; iright; iexact Hw
    imodintro
    iexact Hsc
  · iunfold connMuW at Hw Hw2
    icases Hw with ⟨%rw1, %i1, %n1, >Hrw1, -⟩
    icases Hw2 with ⟨%rw2, %i2, %n2, >Hrw2, -⟩
    iexfalso
    iapply loc_pointsto_excl $$ [Hrw1 Hrw2]
    iframe

variable [HasExt netExt] [π : NetProtoGS]

/-- `exitIdleMode` over its callees' specs (the model's `exitIdleMode`, `model_clientconn.go:158-192`). -/
theorem grpc.ClientConn.exitIdleMode.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_RWLock : sync.rwmutex.RWMutex.Lock.spec (GF := GF) (hG := hG))
    (wp_RWUnlock : sync.rwmutex.RWMutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_updateState : grpc.connectivityStateManager.updateState.spec (GF := GF) (hG := hG))
    (wp_newCCR : grpc.newCCResolverWrapper.spec (GF := GF) (hG := hG))
    (wp_update : grpc.ccResolverWrapper.update.spec (GF := GF) (hG := hG))
    (wp_UpdateState : grpc.ccResolverWrapper.UpdateState.spec (GF := GF) (hG := hG))
    (wp_ParseSC : grpc.ccResolverWrapper.ParseServiceConfig.spec (GF := GF) (hG := hG))
    (wp_ptBuild : grpc.internal.resolver.passthrough.passthroughBuilder.Build.spec (GF := GF) (hG := hG))
    (wp_New : _root_.Perennial.errors.New.spec (GF := GF) (hG := hG)) :
    grpc.ClientConn.exitIdleMode.spec (GF := GF) (hG := hG) := by
  intro conn addrs noErr
  wp_start as ⟨Hfr, #Hall⟩
  iunfold grpcConnFresh at Hfr
  icases Hfr with ⟨%γ, %ics, %dopts, %Ok, #Hcore, Htok, #Hne⟩
  ihave #Hcore0 := Hcore
  ihave #Hdok : ccrDialOk (GF := GF) conn addrs $$ []
  · iunfold ccrDialOk
    iexists γ, ics, dopts, Ok
    iframe #
  iunfold grpcConnCore at Hcore
  icases Hcore with ⟨%t, %pt, %au, %d, %rb, %ctx, %cancel, %csm, %kp, %pcs, %S, #Ht, #Hpt, #Hau, #Hd,
    #Hrb, #Hctx, #Hcancel, #Hcsm, #Hkp, %Hics, #Hdopts, #Hpcs, #Hcreds, #Hpin, #Hbld, #HcsmOk,
    #HidleMu, #HmuInv, #Hlce, #HctxOk, #Hpkg⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  try wp_auto
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  icases HidleMu with ⟨%γHidleMu, #HidleMu⟩
  wp_apply wp_Lock $$ [$HidleMu] as ⟨HidleLk, HI⟩
  iunfold connIdleInv at HI
  icases HI with ⟨%rw0, Hw0, HIarm⟩
  try wp_auto
  iunfold connMuInv at HmuInv
  icases HmuInv with ⟨#Hguard, #HmuI, #Hrd⟩
  wp_apply (_root_.Perennial.sync.RWMutex.wp_Lock_guard_of wp_RWLock) $$ [$Hguard] as ⟨HmuLk, Hsc⟩
  imod connMu_take γ conn addrs $$ HmuI Hsc with Hw
  iunfold connMuW at Hw
  icases Hw with ⟨%rw, %idle, %n, >Hrw, >Hidle, >Hn, >Hwrap, >%Hidle_rw, Hrwok, Hstr⟩
  icases Hstr with (⟨%s, %M, >Hs, >%Hsnn, HM, Hcl⟩ | ⟨-, -, >Hfd⟩)
  rotate_left
  · ihave %Hv := dghostVar_valid_2 γ.fresh () (DFrac.own 1) () DFrac.discard $$ Htok Hfd
    exfalso
    have h := (DFrac.valid_own_op_discard (q := 1)).1 Hv.1
    exact absurd h (by simp)
  wp_auto
  wp_if_destruct
  · exfalso
    exact Hsnn rfl
  cases idle
  · -- not idle: an earlier call built the resolver
    simp only [Bool.not_false]
    wp_auto
    imod connMu_give γ conn addrs $$ HmuI [Hrw Hidle Hn Hwrap Hrwok Hs HM Hcl] with Hsc
    · inext
      iunfold connMuW
      iexists rw, false, n
      iframe
      isplitr
      · ipureintro; intro h; cases h
      ileft
      iexists s, M
      iframe
      ipureintro; exact Hsnn
    wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk $Hsc]
    try wp_auto
    wp_apply wp_Unlock $$ [$HidleMu $HidleLk Hw0 HIarm]
    · inext
      iunfold connIdleInv
      iexists rw0
      iframe
    try wp_auto
    iapply HΦ
    isplitr
    · ipureintro; intro _; rfl
    iunfold grpcConnFresh
    iexists γ, ics, dopts, Ok
    iframe #
    iframe
  simp only [Bool.not_true]
  wp_auto
  have hrw : rw = null := Hidle_rw rfl
  subst hrw
  icombine Hw0 Hwrap gives %Hag
  obtain ⟨-, hrw0⟩ := Hag
  subst hrw0
  icases HIarm with (⟨-, HS⟩ | ⟨%Hne0, -⟩)
  rotate_left
  · exact absurd rfl Hne0
  wp_apply wp_newCCR conn addrs as %ccr ⟨%Hccrnn, #Hccr, Hres⟩
  imod dghostVar_update_halves ccr γ.wrap null null $$ Hw0 Hwrap with ⟨Hw0, Hwrap⟩
  imod connMu_give γ conn addrs $$ HmuI [Hrw Hidle Hn Hwrap Hs HM Hcl] with Hsc
  · inext
    iunfold connMuW
    iexists ccr, false, n
    iframe
    isplitr
    · ipureintro; intro h; cases h
    isplitr
    · iright; iexact Hccr
    ileft
    iexists s, M
    iframe
    ipureintro; exact Hsnn
  wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk $Hsc]
  try wp_auto
  wp_apply wp_updateState $$ [$HcsmOk]
  try wp_auto
  ihave #Hd2 := Hd
  iStructNamedPrefix Hd2 "d"
  iStructNamedPrefix dcopts "c"
  wp_auto
  ihave #Hccok : grpcResolverCCOk
      (interface.mkOk (go.GoType.PointerType ccResolverWrapper.ty) #ccr) addrs $$ []
  · iunfold grpcResolverCCOk
    iexists ⟨go.GoType.PointerType ccResolverWrapper.ty, #ccr⟩
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; rfl
    isplitr
    · iintro !> %st !> %Ψ #Hst HΨ
      wp_apply wp_UpdateState $$ [$Hccr $Hdok $Hst]
      iapply HΨ; itrivial
    · iintro !> %js !> %Ψ %Hjs HΨ
      ihave #Hccr2 := Hccr
      iunfold ccrOk at Hccr2
      icases Hccr2 with ⟨#Hcc, -⟩
      wp_apply wp_ParseSC $$ [$Hcc $Hd] as %p ⟨%Hp, #Hsc⟩
      · ipureintro; exact Hjs
      iapply HΨ
      iframe #
      ipureintro; exact Hp
  by_cases hn : noErr
  · ihave Hne2 := Hne $$ %hn
    icases Hne2 with ⟨%p, %pt', #Hrb', #Hpt', %Hep, %Hein⟩
    icombine Hrb Hrb' gives %Hrbe
    icombine Hpt Hpt' gives %Hpte
    subst Hrbe Hpte
    wp_apply wp_ptBuild p pt _ _ addrs $$ [$Hccok] as %res %err ⟨%Herr, Hpost⟩
    · ipureintro; exact Hein
    have Hen : err = GoInterface.nil := Herr Hep
    subst Hen
    icases Hpost with (⟨-, Hbuilt⟩ | ⟨%e, %He, -⟩)
    rotate_left
    · cases He
    ispecialize Hbuilt $$ HS
    wp_auto
    wp_apply wp_Unlock $$ [$HidleMu $HidleLk Hw0 Hres Hbuilt]
    · inext
      iunfold connIdleInv
      iexists ccr
      iframe
      iright
      isplitr
      · ipureintro; exact Hccrnn
      iframe #
      iexists res
      iframe
    try wp_auto
    iapply HΦ
    isplitr
    · ipureintro; intro _; rfl
    iunfold grpcConnFresh
    iexists γ, ics, dopts, Ok
    iframe #
    iframe
  · iunfold connBuilderOk at Hbld
    icases Hbld with ⟨%ii, %Hii, #HB⟩
    subst Hii
    wp_apply HB $$ [$HS $Hccok] as %res %err Hpost
    icases Hpost with (⟨%Hen, Hbuilt⟩ | ⟨%e, %He, #Herrs, HS⟩)
    · subst Hen
      wp_auto
      wp_apply wp_Unlock $$ [$HidleMu $HidleLk Hw0 Hres Hbuilt]
      · inext
        iunfold connIdleInv
        iexists ccr
        iframe
        iright
        isplitr
        · ipureintro; exact Hccrnn
        iframe #
        iexists res
        iframe
      try wp_auto
      iapply HΦ
      isplitr
      · ipureintro; intro _; rfl
      iunfold grpcConnFresh
      iexists γ, ics, dopts, Ok
      iframe #
      iframe
    · subst He
      wp_auto
      wp_apply wp_updateState $$ [$HcsmOk]
      try wp_auto
      ihave Hnil := ownSlice_nil (V := google_golang_org.grpc.resolver.Address) (GF := GF) (DFrac.own 1)
      wp_apply wp_update ccr conn addrs slice.nil (DFrac.own 1) [] $$ [$Hccr $Hdok $Hnil] as -
      · ipureintro; intro a ha; cases ha
      try wp_auto
      iunfold fmt.stringMethodSpec at Herrs
      wp_apply Herrs
      iintro %str
      try wp_auto
      wp_apply wp_New as %e2 ⟨-, -⟩
      try wp_auto
      wp_apply wp_Unlock $$ [$HidleMu $HidleLk Hw0 Hres HS]
      · inext
        iunfold connIdleInv
        iexists ccr
        iframe
        iright
        isplitr
        · ipureintro; exact Hccrnn
        iframe #
        iexists GoInterface.nil
        iframe
        try (ileft; iframe; ipureintro; rfl)
      try wp_auto
      iapply HΦ
      isplitr
      · ipureintro; intro h; exact absurd h hn
      iunfold grpcConnFresh
      iexists γ, ics, dopts, Ok
      iframe #
      iframe

/-- `exitIdleMode` on any connection (`specCore`): the fresh proof's general arm (the builder's contract,
`connBuilderOk`), and the closed connection's arm, which returns `errConnClosing` (grpc's package fact). The
`Build` failure's error is built by Perennial's `errors.New` body (`errors.New.wp_proofErrorString`: its message field),
so that it is told apart from `errConnClosing`. -/
theorem grpc.ClientConn.exitIdleMode.wp_proofCore
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_RWLock : sync.rwmutex.RWMutex.Lock.spec (GF := GF) (hG := hG))
    (wp_RWUnlock : sync.rwmutex.RWMutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_updateState : grpc.connectivityStateManager.updateState.spec (GF := GF) (hG := hG))
    (wp_newCCR : grpc.newCCResolverWrapper.spec (GF := GF) (hG := hG))
    (wp_update : grpc.ccResolverWrapper.update.spec (GF := GF) (hG := hG))
    (wp_UpdateState : grpc.ccResolverWrapper.UpdateState.spec (GF := GF) (hG := hG))
    (wp_ParseSC : grpc.ccResolverWrapper.ParseServiceConfig.spec (GF := GF) (hG := hG)) :
    grpc.ClientConn.exitIdleMode.specCore (GF := GF) (hG := hG) := by
  intro conn γ addrs ics dopts Ok
  wp_start as ⟨#Hcore, #Hall⟩
  ihave #Hcore0 := Hcore
  ihave #Hdok : ccrDialOk (GF := GF) conn addrs $$ []
  · iunfold ccrDialOk
    iexists γ, ics, dopts, Ok
    iframe #
  iunfold grpcConnCore at Hcore
  icases Hcore with ⟨%t, %pt, %au, %d, %rb, %ctx, %cancel, %csm, %kp, %pcs, %S, #Ht, #Hpt, #Hau, #Hd,
    #Hrb, #Hctx, #Hcancel, #Hcsm, #Hkp, %Hics, #Hdopts, #Hpcs, #Hcreds, #Hpin, #Hbld, #HcsmOk,
    #HidleMu, #HmuInv, #Hlce, #HctxOk, #Hpkg⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%x0, #Hecc, #Hecf⟩, -⟩
  try wp_auto
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  icases HidleMu with ⟨%γHidleMu, #HidleMu⟩
  wp_apply wp_Lock $$ [$HidleMu] as ⟨HidleLk, HI⟩
  iunfold connIdleInv at HI
  icases HI with ⟨%rw0, Hw0, HIarm⟩
  try wp_auto
  iunfold connMuInv at HmuInv
  icases HmuInv with ⟨#Hguard, #HmuI, #Hrd⟩
  wp_apply (_root_.Perennial.sync.RWMutex.wp_Lock_guard_of wp_RWLock) $$ [$Hguard] as ⟨HmuLk, Hsc⟩
  imod connMu_take γ conn addrs $$ HmuI Hsc with Hw
  iunfold connMuW at Hw
  icases Hw with ⟨%rw, %idle, %n, >Hrw, >Hidle, >Hn, >Hwrap, >%Hidle_rw, Hrwok, Hstr⟩
  icases Hstr with (⟨%s, %M, >Hs, >%Hsnn, HM, Hcl⟩ | ⟨Hclosed, >%Hrwn, >#Hfd⟩)
  rotate_left
  · -- closed: `errConnClosing`
    iunfold grpcConnClosedRaw at Hclosed
    icases Hclosed with >#Hclosed
    wp_auto
    imod connMu_give γ conn addrs $$ HmuI [Hrw Hidle Hn Hwrap Hrwok] with Hsc
    · inext
      iunfold connMuW
      iexists rw, idle, n
      iframe
      isplitr
      · ipureintro; exact Hidle_rw
      iright
      iunfold grpcConnClosedRaw
      iframe #
      ipureintro; exact Hrwn
    wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk $Hsc]
    try wp_auto
    wp_apply wp_Unlock $$ [$HidleMu $HidleLk Hw0 HIarm]
    · inext
      iunfold connIdleInv
      iexists rw0
      iframe
    try wp_auto
    iapply HΦ
    iright; ileft
    iexact Hecc
  wp_auto
  wp_if_destruct
  · exfalso
    exact Hsnn rfl
  cases idle
  · -- not idle: an earlier call built the resolver
    simp only [Bool.not_false]
    wp_auto
    imod connMu_give γ conn addrs $$ HmuI [Hrw Hidle Hn Hwrap Hrwok Hs HM Hcl] with Hsc
    · inext
      iunfold connMuW
      iexists rw, false, n
      iframe
      isplitr
      · ipureintro; intro h; cases h
      ileft
      iexists s, M
      iframe
      ipureintro; exact Hsnn
    wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk $Hsc]
    try wp_auto
    wp_apply wp_Unlock $$ [$HidleMu $HidleLk Hw0 HIarm]
    · inext
      iunfold connIdleInv
      iexists rw0
      iframe
    try wp_auto
    iapply HΦ
    ileft
    ipureintro; rfl
  simp only [Bool.not_true]
  wp_auto
  have hrw : rw = null := Hidle_rw rfl
  subst hrw
  icombine Hw0 Hwrap gives %Hag
  obtain ⟨-, hrw0⟩ := Hag
  subst hrw0
  icases HIarm with (⟨-, HS⟩ | ⟨%Hne0, -⟩)
  rotate_left
  · exact absurd rfl Hne0
  wp_apply wp_newCCR conn addrs as %ccr ⟨%Hccrnn, #Hccr, Hres⟩
  imod dghostVar_update_halves ccr γ.wrap null null $$ Hw0 Hwrap with ⟨Hw0, Hwrap⟩
  imod connMu_give γ conn addrs $$ HmuI [Hrw Hidle Hn Hwrap Hs HM Hcl] with Hsc
  · inext
    iunfold connMuW
    iexists ccr, false, n
    iframe
    isplitr
    · ipureintro; intro h; cases h
    isplitr
    · iright; iexact Hccr
    ileft
    iexists s, M
    iframe
    ipureintro; exact Hsnn
  wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk $Hsc]
  try wp_auto
  wp_apply wp_updateState $$ [$HcsmOk]
  try wp_auto
  ihave #Hd2 := Hd
  iStructNamedPrefix Hd2 "d"
  iStructNamedPrefix dcopts "c"
  wp_auto
  ihave #Hccok : grpcResolverCCOk
      (interface.mkOk (go.GoType.PointerType ccResolverWrapper.ty) #ccr) addrs $$ []
  · iunfold grpcResolverCCOk
    iexists ⟨go.GoType.PointerType ccResolverWrapper.ty, #ccr⟩
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; rfl
    isplitr
    · iintro !> %st !> %Ψ #Hst HΨ
      wp_apply wp_UpdateState $$ [$Hccr $Hdok $Hst]
      iapply HΨ; itrivial
    · iintro !> %js !> %Ψ %Hjs HΨ
      ihave #Hccr2 := Hccr
      iunfold ccrOk at Hccr2
      icases Hccr2 with ⟨#Hcc, -⟩
      wp_apply wp_ParseSC $$ [$Hcc $Hd] as %p ⟨%Hp, #Hsc⟩
      · ipureintro; exact Hjs
      iapply HΨ
      iframe #
      ipureintro; exact Hp
  iunfold connBuilderOk at Hbld
  icases Hbld with ⟨%ii, %Hii, #HB⟩
  subst Hii
  wp_apply HB $$ [$HS $Hccok] as %res %err Hpost
  icases Hpost with (⟨%Hen, Hbuilt⟩ | ⟨%e, %He, #Herrs, HS⟩)
  · subst Hen
    wp_auto
    wp_apply wp_Unlock $$ [$HidleMu $HidleLk Hw0 Hres Hbuilt]
    · inext
      iunfold connIdleInv
      iexists ccr
      iframe
      iright
      isplitr
      · ipureintro; exact Hccrnn
      iframe #
      iexists res
      iframe
    try wp_auto
    iapply HΦ
    ileft
    ipureintro; rfl
  · subst He
    wp_auto
    wp_apply wp_updateState $$ [$HcsmOk]
    try wp_auto
    ihave Hnil := ownSlice_nil (V := google_golang_org.grpc.resolver.Address) (GF := GF) (DFrac.own 1)
    wp_apply wp_update ccr conn addrs slice.nil (DFrac.own 1) [] $$ [$Hccr $Hdok $Hnil] as -
    · ipureintro; intro a ha; cases ha
    try wp_auto
    iunfold fmt.stringMethodSpec at Herrs
    wp_apply Herrs
    iintro %str
    try wp_auto
    wp_apply _root_.Perennial.errors.wp_New_errorString as %x2 ⟨#Hx2, -⟩
    try wp_auto
    wp_apply wp_Unlock $$ [$HidleMu $HidleLk Hw0 Hres HS]
    · inext
      iunfold connIdleInv
      iexists ccr
      iframe
      iright
      isplitr
      · ipureintro; exact Hccrnn
      iframe #
      iexists GoInterface.nil
      iframe
      try (ileft; iframe; ipureintro; rfl)
    try wp_auto
    iapply HΦ
    iright; iright
    iexists x2, _
    iframe Hx2
    ipureintro
    refine ⟨rfl, ?_⟩
    intro h
    have h1 := congrArg List.head? h
    simp at h1

end proof

end EtcdGrove
end Perennial
