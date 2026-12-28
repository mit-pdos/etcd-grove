/-
**`bootstrap`'s graceful contract from the restart core** (2026-12-28): `bootstrapGracefulContract`
(`InvRestartGraceful.lean`) from the core's two cases at the files not torn and the read mode `true`
(`bootstrap.specRestartBranch`, `bootstrap.specRestartRecover`), as `bootstrapRestartContract_of_core` gives the
axiom's contract from the cases at the files maybe torn. The files not torn, the core asks nothing of a revival's
take (its token is `False`), so the snapshot directory's handle goes to `bootstrapSnapshot` alone.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestartGraceful
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapRestartBranch

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **The graceful contract from the core**, both cases, for the deployment's names (see the file header). -/
theorem bootstrapGracefulContract_of_core [ReceiptBoundLe GF (2 ^ 60)]
    (hk : bootstrap.specRestartBranch (GF := GF) (hG := hG))
    (hr : bootstrap.specRestartRecover (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ps : List w64)
    (Hvs : γ.vs = ps) (Hvsb : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hpsne : ps ≠ []) (Hpsnd : ps.Nodup) (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps) (Hlog : srvBootLogOk ps γ.boot)
    (Hid : id = bootGo.id cfg U) (HidOk : bootGo.idRaftOk cfg U)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
      bootstrapGracefulContract cfg U γ id N dir := by
  iintro #Hpkg
  unfold bootstrapGracefulContract bootstrapAtR
  iintro %σ %i %L %D %M
  isplitl
  · imodintro
    iintro %Hs %a %γd %γm %c %Lk %Ir %rd %g %C %Hp %hrd
    obtain ⟨h1, h2, h3, h4, h5, h6, hpos, hbl, h7, h8, h9, h10, hso, h11, h12, hvot, h13, h14, h16⟩ := Hp
    have hc := hk cfg U γ id N dir ps σ Hs i L D M a (monoNatAuthOwn γm 1 c) γd (srvImageM γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) Lk Ir rd
      (cond g (snap.defragTmpOwn (config.snapDirOf cfg.DataDir')) C)
      walFilesR_opens hrd Hvs Hvsb Hpsne Hpsnd
      Hps0 Hidps Hlog hpos hbl Hid HidOk Hdir ⟨h1, h2, h3, h4, h5, h7, h8, h9, h10, h11,
        -- (F12 (A1)) past the boot log the applied prefix is the whole boot log
        by rw [restModelAt_min_full _ _ _ _ (by omega), take_min_full γ.boot _ _ rfl (by omega)]; exact h12,
        by rw [restModelAt_min_full _ _ _ _ (by omega)]; exact hvot,
        by rw [restModelAt_min_full _ _ _ _ (by omega)]; exact h13, h14, h16⟩
      (fun _ => hso)
    ihave Hc := hc $$ Hpkg
    unfold srvFilesRA
    iintro Himg Hpair %Φ
    ihave Hc2 := Hc $$ Himg Hpair %Φ
    icases Hc2 with #Hc2
    iintro !> ⟨Hzap, Hfg, Hvoff, Hro, Hreg, HMc, Hfiles, Harea, Htp, Hdirs, ⟨%hsd, Hpre, Hγm⟩, Htok, HLB, HIr⟩ HΦ
    -- (F1 option 2, 2026-12-04) the handle (the prefix's or the open one) for `bootstrapSnapshot`, its bare one for the
    -- torn law and the take
    icases snapDirArm_split _ _ _ _ g C $$ Hpre with ⟨#Hh, Hpre⟩
    iapply Hc2 $$ [Hzap Hfg Hvoff Hro Hreg HMc Hfiles Harea Htp Hdirs Htok Hγm Hpre HLB HIr]
    · iframe Hzap Hfg Hvoff Hro Hreg HMc Hfiles Harea Htp Hdirs Htok HLB HIr
      isplitl [Hpre]
      · iexact Hpre
      isplitr
      · iexists ()
        isplitr
        · iintro !>; itrivial
        iintro %j' - Hsv
        iexfalso; iexact Hsv
      iexact Hγm
    inext
    iintro %b %err ⟨Htt, Hb⟩
    iapply HΦ
    iframe Htt
    icases Hb with (%Herr | ⟨%Herr, Hok, HMc, Hγm, #Hsdo, HAll, HC⟩)
    · ileft; ipureintro; exact Herr
    iright
    iframe Hok HMc Hγm Hsdo HAll
    isplitr
    · ipureintro; exact Herr
    iapply snapDirArm_join; iexact HC
  · imodintro
    iintro %Hs %j %Ls %Ds %R' %a %γd %γm %c %Lk %Ir %rd %g %C %Hp %hrd
    obtain ⟨h1, h2, hmeta, h4, h5, hbl, hbb, h6, h7, h8, h9, h10, h11, h12, h13, hvot, h14, h15, h16, h18⟩ := Hp
    have hc := hr cfg U γ id N dir ps σ Hs i D j Ls Ds M R' a (monoNatAuthOwn γm 1 c) γd (srvImageM γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) Lk Ir rd
      (cond g (snap.defragTmpOwn (config.snapDirOf cfg.DataDir')) C)
      walFilesR_opens hrd Hvs Hvsb Hpsne
      Hpsnd Hps0 Hidps Hlog Hid HidOk Hdir hmeta hbl
      ⟨h1, h2, hmeta.1.1, h4, h5, hbb, h6, h7, h8, h9, h10, h11, h12, h13, hvot, h14, h15, h16, h18⟩
    ihave Hc := hc $$ Hpkg
    unfold srvFilesRA
    iintro HpairD Himg Hpair %Φ
    ihave Hc2 := Hc $$ HpairD Himg Hpair %Φ
    icases Hc2 with #Hc2
    iintro !> ⟨Hzap, Hfg, Hvoff, Hro, Hreg, HMc, Hfiles, Harea, Htp, Hsh, Hdirs, ⟨%hsd, Hpre, Hγm⟩, Htok, HLB, HIr⟩ HΦ
    -- (F1 option 2, 2026-12-04) the handle (the prefix's or the open one) for `bootstrapSnapshot`, its bare one for the
    -- torn law and the take
    icases snapDirArm_split _ _ _ _ g C $$ Hpre with ⟨#Hh, Hpre⟩
    iapply Hc2 $$ [Hzap Hfg Hvoff Hro Hreg HMc Hfiles Harea Htp Hsh Hdirs Htok Hγm Hpre HLB HIr]
    · iframe Hzap Hfg Hvoff Hro Hreg HMc Hfiles Harea Htp Hsh Hdirs Htok HLB HIr
      isplitl [Hpre]
      · iexact Hpre
      isplitr
      · iexists ()
        isplitr
        · iintro !>; itrivial
        iintro %j' - Hsv
        iexfalso; iexact Hsv
      iexact Hγm
    inext
    iintro %b %err ⟨Htt, Hb⟩
    iapply HΦ
    iframe Htt
    icases Hb with (%Herr | ⟨%Herr, Hok, HR', HMc, Hγm, #Hsdo, HAll, HC⟩)
    · ileft; ipureintro; exact Herr
    iright
    iframe Hok HR' HMc Hγm Hsdo HAll
    isplitr
    · ipureintro; exact Herr
    iapply snapDirArm_join; iexact HC

end spec

end EtcdGrove
end Perennial
