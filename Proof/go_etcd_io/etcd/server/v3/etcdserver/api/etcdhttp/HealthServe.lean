/-
**`HandleHealth`'s mux, served** (#102 item 9, 2026-12-22): from the registrations `HandleHealth` leaves on a mux of its
own (`healthRegsOk`), a handler of every request to the health address, at `http.Serve`'s shape (each request lent the
thread token of its goroutine). No trusted text: definitions and proved lemmas. Lean-first.
* `srvRdCall_healthLends`: a started server's pools lend a health check's read its resources (`srvRdCall`) for the
  goroutine's thread token: levels 1, 2 and 3, as `srvKaLoan` lends them to a keep-alive loop.
* `healthMuxAnsOk P`: the protocol `P` admits the mux's own `404` and `307`.
* `healthMux_handlerOk`: the mux is a handler of the address.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleHealthDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RunAdapt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx
public import Perennial.Proof.ThreadPool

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

theorem etcdhttp.srvRdCall_healthLends (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (Rs : IProp GF)
    (HL : srvLevels (GF := GF)) :
    srvRevokeBuilt s E ∗ srvRunPool s E γr ∗ committedAtLeast γr c ⊢
      etcdhttp.healthLends iprop(Rs ∗ threadTok) (srvRdCall s E γr c) := by
  have HT : 4 ≤ threadBound GF := by
    have := HL; unfold srvLevels srvLevelK srvRevokeK at this; omega
  iintro ⟨#Hb, #Hrp, #Hc⟩
  ihave ⟨%γ₁, %γ₂, #Hp1, #Hp2⟩ := srvRevokeBuilt_runPools s E $$ Hb
  iunfold srvRunPool at Hrp
  icases Hrp with ⟨%γ₃, #Hp3⟩
  unfold etcdhttp.healthLends
  iintro !> ⟨HRs, Htt⟩ Hlc
  icases (threadTok_level0 (GF := GF)).1 $$ Htt with ⟨Ht0, Htt⟩
  icases (threadTokFrom_succ (GF := GF) 1 (by omega)).1 $$ Htt with ⟨Ht1, Htt⟩
  icases (threadTokFrom_succ (GF := GF) 2 (by omega)).1 $$ Htt with ⟨Ht2, Htt⟩
  icases (threadTokFrom_succ (GF := GF) 3 (by omega)).1 $$ Htt with ⟨Ht3, Htt⟩
  imod threadPool.borrowL raftPoolN 1 γ₁ (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full)
    $$ [Hp1 Ht1] with ⟨HB1, Hl1⟩
  · iframe; iframe #
  imod threadPool.borrowL srvRevokeInnerN 2 γ₂ iprop(srvLeadTimeReader s ∗ E.RD) ⊤
    (fun _ _ => CoPset.mem_full) $$ [Hp2 Ht2] with ⟨HB2, Hl2⟩
  · iframe; iframe #
  imod threadPool.borrowL srvRunN 3 γ₃
    iprop(mvcc.api.mvccReaders E.γ 1 ∗ srvReadReader s γr ∗ srvBemuReader s) ⊤
    (fun _ _ => CoPset.mem_full) $$ [Hp3 Ht3] with ⟨HB3, Hl3⟩
  · iframe; iframe #
  ihave HB : iprop(▷ (srvLgReader s ∗ (srvLeadTimeReader s ∗ E.RD) ∗
      (mvcc.api.mvccReaders E.γ 1 ∗ srvReadReader s γr ∗ srvBemuReader s))) $$ [HB1 HB2 HB3]
  · inext; iframe
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc HB with ⟨Hlg, ⟨Hlt, HRD⟩, ⟨Hmv, Hrr, Hbe⟩⟩
  imodintro
  iunfold srvRdCall
  isplitl [HRD Hlg Hrr Hmv]
  · iframe; iframe #
  iintro ⟨Hmv, Hlg, -, Hrr, HRD⟩
  imod threadPool.giveBackL raftPoolN 1 γ₁ (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full)
    $$ [Hp1 Hl1 Hlg] with Ht1
  · iframe; iframe #
  imod threadPool.giveBackL srvRevokeInnerN 2 γ₂ iprop(srvLeadTimeReader s ∗ E.RD) ⊤
    (fun _ _ => CoPset.mem_full) $$ [Hp2 Hl2 Hlt HRD] with Ht2
  · iframe; iframe #
  imod threadPool.giveBackL srvRunN 3 γ₃
    iprop(mvcc.api.mvccReaders E.γ 1 ∗ srvReadReader s γr ∗ srvBemuReader s) ⊤
    (fun _ _ => CoPset.mem_full) $$ [Hp3 Hl3 Hmv Hrr Hbe] with Ht3
  · iframe; iframe #
  imodintro
  iframe HRs
  iapply (threadTok_level0 (GF := GF)).2
  iframe Ht0
  iapply (threadTokFrom_succ (GF := GF) 1 (by omega)).2
  iframe Ht1
  iapply (threadTokFrom_succ (GF := GF) 2 (by omega)).2
  iframe Ht2
  iapply (threadTokFrom_succ (GF := GF) 3 (by omega)).2
  iframe

/-- **The protocol `P` admits the mux's own answers**: its `404`, its `307`, and their headers. -/
def etcdhttp.healthMuxAnsOk (P : http.Proto GF) : Prop :=
  (∀ (R : http.HReq) (γk : GName), ⊢ P.resp R γk (W64 404) http.notFoundBody) ∧
  (∀ (R : http.HReq) (γk : GName) (w : List w8), http.muxRedirBody w → ⊢ P.resp R γk (W64 307) w) ∧
  (∀ R : http.HReq, P.rhdr R []) ∧
  (∀ (R : http.HReq) (loc : GoString), P.rhdr R (http.hdrSet [] go!"Location" loc))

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
  · iapply BigSepL.bigSepL_intro
    iintro !> %i %reg %hreg
    iunfold etcdhttp.healthRegsOk at Hr
    iapply Hr $$ %reg %(List.mem_of_getElem? hreg) HL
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

end serve

end EtcdGrove
end Perennial
