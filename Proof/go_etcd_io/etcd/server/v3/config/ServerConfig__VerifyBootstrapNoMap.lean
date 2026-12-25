/-
Proof of the nil-map variants of `hasLocalMember` and `VerifyBootstrap` (`p2-su-mlaw`, 2026-12-24): the lookup in the nil map
answers nil, and `VerifyBootstrap` returns that error.
-/
module

public import Spec.fmt.ErrorfErr
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__VerifyBootstrapNoMap

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.config.Assumptions]

theorem config.ServerConfig.hasLocalMember.wp_proofNoMapErr (Er : GoInterface → IProp GF)
    (hErrorf : fmt.Errorf.specErr Er (GF := GF) (hG := hG)) :
    config.ServerConfig.hasLocalMember.specNoMapErr Er (GF := GF) (hG := hG) := by
  intro p cfg hm
  replace hm : cfg.InitialPeerURLsMap' = map.nil := hm
  rw [hm]
  wp_start as ⟨#Hname, #Hmapf⟩
  wp_auto
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_apply wp_slice_literal (V := GoInterface)
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨Hasl, -⟩
  wp_apply hErrorf _ _ _ _ (by fmt_no_w) $$ [Hasl] as %e ⟨-, He⟩
  · iframe #; iframe Hasl
    fmt_args_ok
  (try wp_auto)
  iapply HΦ
  iexact He

theorem config.ServerConfig.VerifyBootstrap.wp_proofNoMapErr (Er : GoInterface → IProp GF) [hA : ErrAny Er]
    (hLocal : config.ServerConfig.hasLocalMember.specNoMapErr Er (GF := GF) (hG := hG)) :
    config.ServerConfig.VerifyBootstrap.specNoMapErr Er (GF := GF) (hG := hG) := by
  intro p cfg hm
  wp_start as ⟨#Hname, #Hmapf⟩
  wp_auto
  wp_apply hLocal p cfg hm $$ [] as %err He
  · iframe #
  ihave %Hne := hA.ne _ $$ He
  obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei => exact ⟨ei, rfl⟩
  wp_auto
  iapply HΦ
  iexact He

end proof

end EtcdGrove
end Perennial
