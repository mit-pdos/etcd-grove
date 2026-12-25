/-
The proof of `transport.newKeepAliveListener`, over `net.Listen`, `(*net.ListenConfig).Listen` and
`NewKeepAliveListener`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.newKeepAliveListener
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.NewKeepAliveListener
public import Net.Spec.net.Listen
public import Net.Spec.net.ListenConfig__Listen

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
variable [π : NetProtoGS]

theorem transport.newKeepAliveListener.wp_proof
    (hListen : _root_.Perennial.net.Listen.spec (GF := GF) (hG := hG))
    (hCfg : _root_.Perennial.net.ListenConfig.Listen.spec (GF := GF) (hG := hG))
    (hNew : transport.NewKeepAliveListener.spec (GF := GF) (hG := hG))
    (hServe : netListenerOpenOn_lisServeFinal.law (GF := GF) (hG := hG))
    (hErr : resErr_netErrOrNil.law (GF := GF) (hG := hG))
    (hRd : resErr_errReadable.law (GF := GF) (hG := hG)) :
    transport.newKeepAliveListener.spec (GF := GF) (hG := hG) := by
  intro cfg dc lc la P Q hctl
  wp_start as ⟨#Ha, Hcfg⟩
  ihave #Hnet : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · iPkgInit
  ihave #Hsys : syscall.errnoOk $$ []
  · iapply net.errnoOk_of_poll
    iPkgInit
  iunfold lisAddrProto at Ha
  icases Ha with ⟨%hla, #Hau, #HP⟩
  wp_auto
  by_cases hc : cfg = null
  · subst hc
    wp_auto
    wp_apply hListen go!"tcp" (Or.inl rfl) la $$ [] as %li %err H
    · isplit
      · ipureintro; exact hla
      · iexact Hau
    icases H with (⟨%he, %lv, #Hl, Hlis, #Hon⟩ | ⟨%x, -, #HE⟩)
    · subst he
      wp_auto
      ihave Ho := netListenerOpenOn_of_listen li lv la $$ [$Hl $Hlis $Hon]
      iapply fupd_wp
      imod hServe li la P Q $$ [$Ho $HP] with ⟨Hs, -⟩
      imodintro
      wp_apply hNew li go!"tcp" null la P Q (by decide) $$ [Hs] as %l' Hs
      · iframe Hs
      iapply HΦ
      iframe Hcfg
      ileft
      iframe Hs
      ipureintro; rfl
    · ihave #Hrd := hRd _ _ _ _ _ _ $$ [$Hsys $HE]
      ihave #He := hErr _ _ _ _ _ _ _ net.edTyped_none $$ [$Hsys $HE]
      ihave %hnn := net.resErr_netErr _ _ _ _ _ _ _ $$ HE
      have hne : err ≠ interface.nil := net.netErr_ne_nil (hnn.2 (by simp))
      iunfold netErrOrNil at He
      icases He with (%h | #He)
      · exact absurd h hne
      obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
        cases err with
        | nil => exact absurd rfl hne
        | ok ei => exact ⟨ei, rfl⟩
      wp_auto
      iapply HΦ
      iframe Hcfg
      iright
      iframe He
      iframe Hrd
      ipureintro; rfl
  · icases Hcfg with (%h | Hcfg)
    · exact absurd h hc
    rw [decide_eq_false hc]
    wp_auto
    wp_func_call
    wp_auto
    wp_apply hCfg cfg lc dc _ go!"tcp" hctl (Or.inl rfl) la $$ [Hcfg] as %li %err ⟨Hcfg, H⟩
    · iframe Hcfg Hau
      ipureintro; exact hla
    ihave Hcfg : (⌜cfg = null⌝ ∨ cfg ↦{dc} lc) $$ [Hcfg]
    · iright; iexact Hcfg
    icases H with (⟨%he, %lv, #Hl, Hlis, #Hon⟩ | ⟨%x, -, #HE⟩)
    · subst he
      wp_auto
      ihave Ho := netListenerOpenOn_of_listen li lv la $$ [$Hl $Hlis $Hon]
      iapply fupd_wp
      imod hServe li la P Q $$ [$Ho $HP] with ⟨Hs, -⟩
      imodintro
      wp_apply hNew li go!"tcp" null la P Q (by decide) $$ [Hs] as %l' Hs
      · iframe Hs
      iapply HΦ
      iframe Hcfg
      ileft
      iframe Hs
      ipureintro; rfl
    · ihave #Hrd := hRd _ _ _ _ _ _ $$ [$Hsys $HE]
      ihave #He := hErr _ _ _ _ _ _ _ net.edTyped_none $$ [$Hsys $HE]
      ihave %hnn := net.resErr_netErr _ _ _ _ _ _ _ $$ HE
      have hne : err ≠ interface.nil := net.netErr_ne_nil (hnn.2 (by simp))
      iunfold netErrOrNil at He
      icases He with (%h | #He)
      · exact absurd h hne
      obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
        cases err with
        | nil => exact absurd rfl hne
        | ok ei => exact ⟨ei, rfl⟩
      wp_auto
      iapply HΦ
      iframe Hcfg
      iright
      iframe He
      iframe Hrd
      ipureintro; rfl

end proof

end EtcdGrove
end Perennial
