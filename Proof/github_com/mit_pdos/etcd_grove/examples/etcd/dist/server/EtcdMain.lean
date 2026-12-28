/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/server/EtcdMain.lean`, over the checks' specs, `Args`' and etcd's `main` (`mainRuns`).
Each check that passes gives its conjunct of `mainEnvOk`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.EtcdMain
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Args
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.etcdEnvSet
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.notifySocketSet
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.proxyEnvSet
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.inCluster

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]

theorem EtcdMain.wp_proof (Q : IProp GF) (c : server.Config) (ps : List server.Peer)
    (wp_proxyEnvSet : proxyEnvSet.spec (GF := GF) (hG := hG))
    (wp_etcdEnvSet : etcdEnvSet.spec (GF := GF) (hG := hG))
    (wp_notifySocketSet : notifySocketSet.spec (GF := GF) (hG := hG))
    (wp_inCluster : inCluster.spec (GF := GF) (hG := hG))
    (wp_Args : Args.spec (GF := GF) (hG := hG))
    (hMain : mainRuns (hG := hG) Q c ps) :
    EtcdMain.spec (GF := GF) (hG := hG) Q c ps := by
  intro _ _ _ hcorrupt hret hdisc
  have hP := @wp_proxyEnvSet ‹_› ‹_› ‹_›
  have hE := @wp_etcdEnvSet ‹_› ‹_› ‹_›
  have hN := @wp_notifySocketSet ‹_› ‹_› ‹_›
  wp_start as ⟨#Hcl, HQ⟩
  ihave #Htl : isPkgInit (PROP := IProp GF) pkg_id.internal.testlog $$ []
  · iPkgInit
  wp_auto
  wp_apply hP $$ Htl as %b1 Hproxy
  cases b1 with
  | true => wp_auto; iapply HΦ; itrivial
  | false =>
  wp_auto
  wp_apply hE as %b2 Henv
  cases b2 with
  | true => wp_auto; iapply HΦ; itrivial
  | false =>
  wp_auto
  wp_apply hN $$ Htl as %b4 Hns
  cases b4 with
  | true => wp_auto; iapply HΦ; itrivial
  | false =>
  wp_auto
  wp_apply wp_inCluster $$ Hcl as %b3 -
  cases b3 with
  | false => wp_auto; iapply HΦ; itrivial
  | true =>
  wp_auto
  wp_apply wp_Args c ps [] hcorrupt hret (by decide) $$ [] as %sl Hsl
  · iframe #
    rw [hdisc]
    iapply ownSlice_nil
  rw [argTextsD_none]
  imod ownSlice_persist $$ Hsl with #Hsl
  simp only [Bool.false_eq_true, ↓reduceIte]
  wp_apply hMain sl $$ [Hproxy Henv Hns HQ] as %v Hf
  · iunfold mainEnvOk
    iframe
    iframe #
  iexfalso
  iexact Hf

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial
