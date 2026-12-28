/-
**`HandleHealth`'s mux, served** (#102 item 9, 2026-12-22): from the registrations `HandleHealth` leaves on a mux of its
own (`healthRegsOk`), a handler of every request to the health address, at `http.Serve`'s shape (each request lent the
thread token of its goroutine). No trusted text: definitions and proved lemmas. Lean-first.
* `healthCall_lends`: a started server's pools lend a health check's read its resources (`healthCall`) for the
  goroutine's thread token: levels 1 to 4, and level 5, which it attaches with.
* `healthMuxAnsOk P`: the protocol `P` admits the mux's own `404` and `307`.
* `healthMux_handlerOk`: the mux is a handler of the address.
* `healthServeAt s a`: what a member that serves its health endpoints at `a` has, from its start; `wp_HandleHealth_at`
  and `wp_ServeHealth_shared`: the two calls that serve them, `etcdhttp.HandleHealth(lg, mux, s)` on a new mux and
  `http.Serve(l, mux)`, of a listener the member may close.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleHealthDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.AlarmFactsRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RunAdapt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleHealth
public import Proof.net.http.Axioms
public import Perennial.Proof.ThreadPool
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.PeerLend

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section serve
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

theorem etcdhttp.healthCall_lends (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (fl nv : Bool) (Rs : IProp GF)
    (hnv : fl = false → nv = true) (HL : srvLevels (GF := GF)) :
    srvRevokeBuilt s E ∗ srvReqPools s E γr nv ∗ committedAtLeast γr c ⊢
      ∃ γg : GoNames, etcdhttp.healthLends iprop(Rs ∗ threadTok) (etcdhttp.healthCall s E γr c fl γg nv) := by
  have HT : 6 ≤ threadBound GF := by
    have := HL; unfold srvLevels srvLevelK srvRevokeK at this; omega
  iintro ⟨#Hb, #Hrp, #Hc⟩
  ihave ⟨%γ₁, %γ₂, #Hp1, #Hp2⟩ := srvRevokeBuilt_runPools s E $$ Hb
  ihave ⟨%γg, #HB⟩ := srvReqPools_borrow s E γr nv $$ Hrp
  iexists γg
  unfold etcdhttp.healthLends
  iintro !> ⟨HRs, Htt⟩ Hlc
  icases (etcdhttp.threadTok_levels05 (GF := GF) HT).1 $$ Htt with ⟨Ht0, Ht1, Ht2, Ht34, Ht5, Ht6⟩
  imod threadPool.borrowL raftPoolN 1 γ₁ (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full)
    $$ [$Hp1 $Ht1] with ⟨HB1, Hl1⟩
  imod threadPool.borrowL srvRevokeInnerN 2 γ₂ iprop(srvLeadTimeReader s ∗ E.RD) ⊤
    (fun _ _ => CoPset.mem_full) $$ [$Hp2 $Ht2] with ⟨HB2, Hl2⟩
  imod HB $$ Ht34 with ⟨HL, Hback⟩
  ihave HA : iprop(▷ (srvLgReader s ∗ (srvLeadTimeReader s ∗ E.RD) ∗ srvReqLoan s E γr γg nv)) $$ [HB1 HB2 HL]
  · inext; iframe HB1 HB2 HL
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc HA with ⟨Hlg, ⟨Hlt, HRD⟩, HL⟩
  iunfold srvReqLoan at HL
  icases HL with ⟨⟨Hwg, Hsr⟩, Hbe, Hrr⟩
  imodintro
  iunfold etcdhttp.healthCall
  isplitl [HRD Hlg Hrr Hwg Hsr Ht5]
  · iframe HRD Hlg Hrr Hc
    isplitr
    · ipureintro; exact hnv
    iunfold srvAttachRes; iframe Hwg Hsr Ht5
  iintro ⟨⟨-, HA⟩, Hlg, -, Hrr, HRD⟩
  iunfold srvAttachRes at HA
  icases HA with ⟨Hwg, Hsr, Ht5⟩
  imod threadPool.giveBackL raftPoolN 1 γ₁ (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full)
    $$ [$Hp1 $Hl1 $Hlg] with Ht1
  imod threadPool.giveBackL srvRevokeInnerN 2 γ₂ iprop(srvLeadTimeReader s ∗ E.RD) ⊤
    (fun _ _ => CoPset.mem_full) $$ [$Hp2 $Hl2 $Hlt $HRD] with Ht2
  imod Hback $$ [Hwg Hsr Hbe Hrr] with Ht34
  · inext; iunfold srvReqLoan; iframe Hwg Hsr Hbe Hrr
  imodintro
  iframe HRs
  iapply (etcdhttp.threadTok_levels05 (GF := GF) HT).2
  iframe Ht0 Ht1 Ht2 Ht34 Ht5 Ht6

/-- **The server the health endpoints check, from a started server's views.** -/
theorem etcdhttp.healthSrv_of_read (hAlarms : EtcdServer.Alarms.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (fl : Bool) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isServerReqM ρ.kv.au s E ρ ∗
      isServerReadM ρ.kv.au s E γr ∗ etcdhttp.healthReadSrv s E ρ γr fl ⊢ etcdhttp.healthSrv s E ρ γr fl := by
  iintro ⟨#Hpkg, #Hq, #Hr, #Hrd⟩
  iunfold etcdhttp.healthSrv
  iframe Hrd
  isplitr
  · iapply (etcdhttp.srvAlarmsP_clean_of_read hAlarms ρ.kv.au s E γr)
    iframe #
  isplitr
  · ihave #H := (isServerReqM_split ρ.kv.au s E ρ).1 $$ Hq
    icases H with ⟨⟨%v, #Hf⟩, -⟩
    iunfold srvReqFieldsAtM at Hf
    icases Hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hlead, -⟩
    iunfold srvLeadInv
    iunfold srvAtomicU64 at Hlead
    iexact Hlead
  iunfold isServerReadM at Hr
  icases Hr with ⟨%v, #Hv⟩
  iunfold srvReadFieldsAtM at Hv
  icases Hv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hs, -⟩
  iunfold srvStatusRO at Hs
  icases Hs with ⟨-, -, #Hc⟩
  iexact Hc

/-- **What a completed read says, when nothing is asked of it.** -/
theorem etcdhttp.healthFreshAt_true (E : apply.AEnv GF) (γr : ReadNames) (c : w64) :
    ⊢ etcdhttp.healthFreshAt (GF := GF) E γr c (fun _ => iprop(True)) := by
  unfold etcdhttp.healthFreshAt
  iintro !> %γk -
  iapply (ncfupd_fupd_l (E2 := ⊤))
  imod (v3rpc.kvLogLb_nil (GF := GF) E.γs) with #HF
  imodintro
  iapply ncfupd_ret
  iexists (fun _ => iprop(True)), []
  iframe HF
  isplitr
  · iunfold kvDep; iright; ipureintro; rfl
  iintro !> -
  iapply ncfupd_ret
  imodintro; itrivial

/-- **The protocol `P` admits the mux's own answers**: its `404`, its `307`, and their headers. -/
def etcdhttp.healthMuxAnsOk (P : http.Proto GF) : Prop :=
  (∀ (R : http.HReq) (γk : GName), ⊢ P.resp R γk (W64 404) http.notFoundBody) ∧
  (∀ (R : http.HReq) (γk : GName) (w : List w8), http.muxRedirBody w → ⊢ P.resp R γk (W64 307) w) ∧
  (∀ R : http.HReq, P.rhdr R []) ∧
  (∀ (R : http.HReq) (loc : GoString), P.rhdr R (http.hdrSet [] go!"Location" loc))

theorem etcdhttp.healthRegs_bigSep (H : http.HttpNet GF) (a : GoString) (Rs X : IProp GF) (pats : List GoString)
    (hs : List (GoString × GoInterface)) :
    □ (etcdhttp.healthRegsOk H a X hs ∗ etcdhttp.healthLends Rs X) ⊢
      [∗list] reg ∈ hs, http.handlerFor H a Rs pats reg.1 reg.2 :=
  BigSepL.bigSepL_intro (fun _ reg h => by
    iintro #⟨Hr, HL⟩
    iunfold etcdhttp.healthRegsOk at Hr
    iapply Hr $$ %reg %(List.mem_of_getElem? h) HL)

/-- **The mux of the health endpoints handles every request of its address**, borrowing for each what lends a check's
read its resources. -/
theorem etcdhttp.healthMux_handlerOk (H : http.HttpNet GF) (hMux : http.mux_handlerOk_spec H)
    (hgo : net.http.godebugHttpmuxgo121 ≠ go!"1") (a : GoString) (Rs X : IProp GF)
    (hAns : etcdhttp.healthMuxAnsOk (H.proto a)) (m : Loc) (hs : List (GoString × GoInterface)) :
    http.muxOwn m hs ∗ etcdhttp.healthRegsOk H a X hs ∗ etcdhttp.healthLends Rs X ⊢
      http.handlerOk H a Rs (interface.mkOk (go.GoType.PointerType
        _root_.Perennial.net.http.ServeMux.ty) #m) := by
  iintro ⟨Hm, #Hr, #HL⟩
  iapply (hMux hgo m hs a Rs) $$ Hm
  · iapply (etcdhttp.healthRegs_bigSep H a Rs X (hs.map Prod.fst) hs)
    iintro !>
    iframe Hr HL
  · iintro !> %R %γk %w %_ -
    isplitr
    · iintro %hw
      subst hw
      iapply (hAns.1 R γk)
    · iintro %hw
      iapply (hAns.2.1 R γk w hw.2)
  · ipureintro
    intro R loc _
    exact ⟨hAns.2.2.1 R, hAns.2.2.2 R loc⟩

/-- **A member that serves the health endpoints of its server `s` at the address `a`** (persistent): the address's
protocol `P`, which admits every answer they give and the mux's own; the server they check; what a completed
linearizable read lets the member say of a request (`healthFreshAt`); and the pools its requests borrow from, of a member that never stops at
`fl = false`. -/
def etcdhttp.healthServeAt (s : Loc) (a : GoString) : IProp GF :=
  iprop(∃ (P : http.Proto GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (fl nv : Bool) (c : w64)
      (Fr : GName → IProp GF),
    ⌜(etcdhttp.healthAddrOk P fl Fr ∧ etcdhttp.healthMuxAnsOk P) ∧ (fl = false → nv = true)⌝ ∗
    http.httpProtoAtG (Gg := hG.goose_globalGS) a P ∗
    etcdhttp.healthSrv s E ρ γr fl ∗ etcdhttp.healthFreshAt E γr c Fr ∗
    srvRevokeBuilt s E ∗ srvReqPools s E γr nv ∗ committedAtLeast γr c)

instance etcdhttp.healthServeAt_persistent (s : Loc) (a : GoString) :
    Persistent (etcdhttp.healthServeAt (GF := GF) s a) := by
  unfold etcdhttp.healthServeAt; infer_instance

/-- **A mux with the health endpoints registered, for the address `a`** (persistent). -/
def etcdhttp.healthMuxAt (mux : Loc) (a : GoString) : IProp GF :=
  iprop(∃ P : http.Proto GF, http.httpProtoAtG (Gg := hG.goose_globalGS) a P ∗
    http.handlerOk ⟨fun _ => P⟩ a iprop(True ∗ threadTok)
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.ServeMux.ty) #mux))

/-- `etcdhttp.HandleHealth(lg, mux, s)` on a new mux, at a member that serves them at `a`. -/
theorem etcdhttp.wp_HandleHealth_at [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
    (wp_HandleHealth : etcdhttp.HandleHealth.spec (GF := GF) (hG := hG)) (HLv : srvLevels (GF := GF))
    (hgo : net.http.godebugHttpmuxgo121 ≠ go!"1") (lg mux s : Loc) (a : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ zapLoggerOk lg ∗
        etcdhttp.healthServeAt s a ∗ http.muxOwn mux [] }}
      (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleHealth)) (Val #lg)) (Val #mux)) (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) #s)))
    {{ RET #(); etcdhttp.healthMuxAt mux a }} := by
  wp_start_folded as ⟨#Hlg, #Hs, Hmux⟩
  iunfold etcdhttp.healthServeAt at Hs
  icases Hs with ⟨%P, %E, %ρ, %γr, %fl, %nv, %c, %Fr, %hP0, #Ha, #Hsrv, #Hfr, #Hrv, #Hrp, #Hc⟩
  obtain ⟨hP, hnv⟩ := hP0
  ihave ⟨%γg, #HL⟩ := etcdhttp.healthCall_lends s E γr c fl nv iprop(True) hnv HLv $$ []
  · iframe #
  wp_apply (wp_HandleHealth ⟨fun _ => P⟩ a lg mux s E ρ γr fl c γg nv Fr [] (fun p _ h => by simp at h) hP.1) $$ [Hmux]
    as ⟨%hs, Hmux, -, #Hregs⟩
  · iframe Hmux; iframe #
  iapply HΦ
  iunfold etcdhttp.healthMuxAt
  iexists P
  iframe Ha
  iapply (etcdhttp.healthMux_handlerOk ⟨fun _ => P⟩ (http.mux_handlerOk_ok _) hgo a iprop(True ∗ threadTok)
    (etcdhttp.healthCall s E γr c fl γg nv) hP.2 mux hs)
  rw [List.nil_append]
  iframe Hmux Hregs
  iexact HL

/-- `http.Serve` of a listener that another thread may close, at its table entry (`http.Serve_sharedOk`). -/
theorem etcdhttp.http_Serve_shared (H : http.HttpNet GF) :
    http.Serve_sharedSpecOf (@! _root_.Perennial.net.http.Serve) H := http.Serve_sharedOk H

/-- `http.Serve(l, mux)`, on the goroutine a member serves its health endpoints from, of a listener that the member may
close (#102 item 6, 2026-12-24). -/
theorem etcdhttp.wp_ServeHealth_shared (l : GoInterface) (mux : Loc) (a : GoString) :
    {{ netListenerServe (hG := hG) l a ∗ etcdhttp.healthMuxAt (GF := GF) mux a }}
      (App (App (Val (@! _root_.Perennial.net.http.Serve)) (Val #l)) (Val #(interface.mkOk (go.GoType.PointerType
        _root_.Perennial.net.http.ServeMux.ty) #mux)))
    {{ (err : GoInterface), RET #err; True }} := by
  wp_start_folded as ⟨Hl, Hm⟩
  iunfold etcdhttp.healthMuxAt at Hm
  icases Hm with ⟨%P, #Ha, Hh⟩
  wp_apply (etcdhttp.http_Serve_shared ⟨fun _ => P⟩ l _ a iprop(True)) $$ [Hl Hh] as %err -
  · iframe Hh
    isplitl [Hl]
    · iunfold http.httpListenerServe
      iframe Hl Ha
    iapply (BigSepL.bigSepL_forall_elim (PROP := IProp GF) (Φ := fun _ (_ : Unit) => iprop(True)))
    iintro %i %x -; itrivial
  iapply HΦ; itrivial

end serve

end EtcdGrove
end Perennial
