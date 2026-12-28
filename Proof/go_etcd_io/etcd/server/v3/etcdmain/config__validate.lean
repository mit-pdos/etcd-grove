/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdmain/config__validate.lean`. Lean-first (real start-up, 2026-12-24).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdmain.config__validate
public import Spec.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue__String

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

theorem etcdmain.config.validate.wp_proof (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp GF)
    (wp_String : flags.SelectiveStringValue.String.spec (GF := GF) (hG := hG))
    (wp_Validate : embed.Config.Validate.spec (GF := GF) (hG := hG) P) :
    etcdmain.config.validate.spec (GF := GF) (hG := hG) P := by
  intro p g f cs fb c lp lc lh lm ap ac K E h1 h2 h3 h4 h5 h6 h7
  wp_start as ⟨#Hv, #Hmv, #Hg, HP, Hec, Hcf, Hfb, Hlp, Hlc, Hlh, Hlm, Hap, Hac⟩
  unfold etcdmain.varsInit
  icases Hmv with ⟨-, -, #Hproxy⟩
  wp_auto
  wp_apply wp_String $$ [Hfb] as Hfb
  · iframe Hfb;
  rw [decide_eq_false (by decide : ¬ (go!"exit" : GoString) = go!"proxy")]
  wp_auto
  wp_apply wp_Validate _ g (DFrac.own 1) c lp lc lh lm ap ac K E h1 h2 h3 h4 h5 h6 h7 $$ [HP Hec Hlp Hlc Hlh Hlm Hap Hac] as %c' ⟨%hs, Hec, #Hlg, Hmu, #Hlgd, Hlp, Hlc, Hlh, Hlm, Hap, Hac⟩
  · iframe; iframe #
  iapply HΦ
  iframe Hec Hmu Hlp Hlc Hlh Hlm Hap Hac
  iframe #
  ipureintro; exact hs

end proof

end EtcdGrove
end Perennial
