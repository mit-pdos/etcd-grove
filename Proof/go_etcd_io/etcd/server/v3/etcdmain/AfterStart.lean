/-
**The statements after `startEtcd` never return** (`etcdmain.afterStart.law`), from what `startEtcd` returns (`etcdmain.startRet`), over the specs of what it
calls, `NOTIFY_SOCKET` unset (`etcdmain.notifySocketUnset`, `AfterStartDefs.lean`) and the law `types.URLs.String.law` (translated by name only): an error
is printed and the program exits, or a started server is waited for. (p2-su-after, 2026-12-25; p2-serveclients, 2026-12-28: `HandleInterrupts` and
`notifySystemd` by their specs, in place of laws) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.AfterStartDefs
public import Spec.go_etcd_io.etcd.pkg.v3.osutil.Exit
public import Spec.os.Exit
public import Spec.strings.Contains
public import Proof.errors.ErrReadable
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__InitialClusterFromName
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Logger__Fatal
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Strings
public import Spec.go_uber_org.zap.Error

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

set_option maxHeartbeats 4000000 in
theorem etcdmain.afterStart.law_holds (S : embed.CfgRefs → etcdmain.MainSt) (d : etcdmain.StartPick) (W : Loc → IProp GF)
    (hS : ∀ r0, etcdmain.startOk (S r0))
    (hns : etcdmain.notifySocketUnset (GF := GF) (hG := hG))
    (wp_HandleInterrupts : osutil.HandleInterrupts.spec (GF := GF) (hG := hG))
    (wp_notifySystemd : etcdmain.notifySystemd.spec (GF := GF) (hG := hG))
    (wp_URLsString : types.URLs.String.law (GF := GF) (hG := hG))
    (wp_Exit : osutil.Exit.spec (GF := GF) (hG := hG))
    (wp_os_Exit : os.Exit.spec (GF := GF) (hG := hG))
    (wp_Contains : _root_.Perennial.strings.Contains.spec (GF := GF) (hG := hG))
    (wp_FromName : embed.Config.InitialClusterFromName.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_Fatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (wp_Error : zap.Error.spec (GF := GF) (hG := hG)) :
    etcdmain.afterStart.law (GF := GF) (hG := hG)
      (fun ec stopped errc err => iprop(∃ r0, etcdmain.startRet (S r0) d (errReadable (hG := hG)) W ec stopped errc err)) := by
  intro cfgP lgP errP stoppedP errcP p lg stopped errc err
  iintro %Φ ⟨#Hpkg, #Hlg, Hcfg, Hlgp, Herrp, Hstp, Hecp, %r0, HQ⟩ HΦ
  unfold etcdmain.startRet
  icases HQ with ⟨%r, %c, %hc, Hec, #Hrefs, -, HQ⟩
  have hso := hS r0
  have hlen : (etcdmain.startURLs (S r0)).advertisePeer.length ≤ 1 := by
    unfold etcdmain.startURLs embed.urlsSt; dsimp only; split <;> simp
  have hplain : ∀ u ∈ (etcdmain.startURLs (S r0)).advertisePeer, http.urlRootPlain u :=
    fun u hu => hso.plain u (List.mem_append_left _ hu)
  iunfold embed.isCfgRefs at Hrefs
  iNamed Hrefs
  unfold etcdmain.afterStart
  icases HQ with (⟨%he, #Hdc, %e, %srv, %γ, #Herrc, -⟩ | ⟨%he, Her⟩)
  · subst he
    try wp_auto
    ihave %hlg := zapLoggerOk_ne_null lg $$ Hlg
    ihave #Hos : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.osutil $$ []
    · iPkgInit
    wp_apply wp_HandleInterrupts lg $$ []
    · iframe #; ipureintro; exact hlg
    try wp_auto
    wp_apply wp_notifySystemd lg hns $$ []
    · iframe #
    try wp_auto
    ihave #Hdc1 := Hdc
    iunfold srvDoneChan at Hdc1
    icases Hdc1 with ⟨%γd, %Qd, #Hdc1⟩
    wp_apply_core chan.wp_select_blocking
    iapply BigAndL.bigAndL_cons.2
    isplit
    · dsimp only [chan.blockingClausePre]
      iexists GoInterface, inferInstance, inferInstance, inferInstance, inferInstance, errc, γ.errc
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply embed.isErrc_chan $$ Herrc
      iapply embed.errc_recv_au errc γ $$ Herrc
      iintro %lerr %ok
      try wp_auto
      wp_apply wp_Error lerr as %f -
      try wp_auto
      wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f]
      isplitr
      · ipureintro; rfl
      iintro %sl -
      try wp_auto
      wp_apply wp_Fatal lg _ _ $$ [] as %v %hF
      · iframe #
      exact hF.elim
    iapply BigAndL.bigAndL_cons.2
    isplit
    · dsimp only [chan.blockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stopped, γd
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply ownBroadcastChan_is_chan $$ Hdc1
      iapply broadcast_chan_receive _ _ _ _ _ $$ Hdc1
      iintro -
      try wp_auto
      wp_apply wp_Exit (W64 0) as %v %hF
      exact hF.elim
    iapply BigAndL.bigAndL_nil.2
    try itrivial
  · ihave #Her1 : errReadable (hG := hG) err $$ [Her]
    · icases Her with (H | H) <;> iexact H
    cases err with
    | nil => exact absurd rfl he
    | ok ei => ?_
    try wp_auto
    wp_apply wp_AsType_readable (GoInterface.ok ei) _ $$ Her1 as %de %found -
    try wp_auto
    cases found with
    | true =>
      try wp_auto
      wp_apply wp_String _ _ as %f1 -
      try wp_auto
      wp_apply wp_Strings _ _ as %f2 -
      try wp_auto
      wp_apply wp_Error _ as %f3 -
      try wp_auto
      wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f1, f2, f3]
      isplitr
      · ipureintro; rfl
      iintro %sl -
      try wp_auto
      wp_apply wp_Warn lg _ _ $$ []
      · iframe #
      try wp_auto
      wp_apply wp_Warn lg _ _ $$ []
      · iframe #
      try wp_auto
      wp_apply wp_os_Exit as %hF
      exact hF.elim
    | false =>
      try wp_auto
      wp_apply wp_Error_readable ei $$ Her1 as %s1 -
      try wp_auto
      wp_apply wp_Contains _ _
      try wp_auto
      generalize decide (go!"include" <:+: s1) = b1
      cases b1
      · -- another error: `Fatal`
        try wp_auto
        wp_apply wp_Error _ as %f1 -
        try wp_auto
        wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f1]
        isplitr
        · ipureintro; rfl
        iintro %sl -
        try wp_auto
        wp_apply wp_Fatal lg _ _ $$ [] as %v %hF
        · iframe #
        exact hF.elim
      try wp_auto
      wp_apply wp_Error_readable ei $$ Her1 as %s2 -
      try wp_auto
      wp_apply wp_Contains _ _
      try wp_auto
      generalize decide (go!"--initial-cluster" <:+: s2) = b2
      cases b2
      · -- another error: `Fatal`
        try wp_auto
        wp_apply wp_Error _ as %f1 -
        try wp_auto
        wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f1]
        isplitr
        · ipureintro; rfl
        iintro %sl -
        try wp_auto
        wp_apply wp_Fatal lg _ _ $$ [] as %v %hF
        · iframe #
        exact hF.elim
      -- the member is not in its initial cluster: what may be missing on the command line, then `os.Exit(1)`
      try wp_auto
      wp_apply wp_Error _ as %f1 -
      try wp_auto
      wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f1]
      isplitr
      · ipureintro; rfl
      iintro %sl -
      try wp_auto
      wp_apply wp_Warn lg _ _ $$ []
      · iframe #
      try wp_auto
      ihave #Hemb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed $$ []
      · iPkgInit
      ihave #Hev := _root_.Perennial.go_etcd_io.etcd.server.v3.embed.embedInit_of_isPkgInit $$ Hemb
      iunfold _root_.Perennial.go_etcd_io.etcd.server.v3.embed.embedInit at Hev
      icases Hev with ⟨-, -, #Hdflt, -⟩
      wp_apply wp_FromName _ (DFrac.own 1) DFrac.discard c _ _ hplain $$ [Hec] as ⟨Hec, -⟩
      · iframe Hec; iexact RadvertisePeer
      try wp_auto
      wp_if_destruct
      all_goals
        try wp_auto
        try
          wp_apply wp_Warn lg _ _ $$ []
          · iframe #
          try wp_auto
        wp_apply wp_URLsString _ _ hlen $$ [] as %us -
        · iframe #
        try wp_auto
        wp_if_destruct
        all_goals
          try wp_auto
          try
            wp_apply wp_Warn lg _ _ $$ []
            · iframe #
            try wp_auto
          wp_apply wp_FromName _ (DFrac.own 1) DFrac.discard c _ _ hplain $$ [Hec] as ⟨Hec, -⟩
          · iframe Hec; iexact RadvertisePeer
          try wp_auto
          wp_if_destruct
          all_goals
            try wp_auto
            try wp_if_destruct
            all_goals
              try wp_auto
              try
                wp_apply wp_Warn lg _ _ $$ []
                · iframe #
                try wp_auto
              wp_apply wp_os_Exit as %hF
              exact hF.elim

end proof

end EtcdGrove
end Perennial
