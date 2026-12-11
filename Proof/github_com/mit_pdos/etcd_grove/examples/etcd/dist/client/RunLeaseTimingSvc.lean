/-
The proof of `RunLeaseTiming.specSvc` (`Spec/.../dist/client/RunLeaseTimingSvc.lean`): `leasetiming.Run`'s spec, then
`Tally`'s (the history's operations boxed, `opsIoOk`, and fewer than `2^60`) and `Counts.String`'s. Lean-first (no
Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunLeaseTimingSvc
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Tally
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Counts__String

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open github_com.mit_pdos.etcd_grove.examples.lib.remote github_com.mit_pdos.etcd_grove.examples.lib
open EtcdGrove.leasetiming

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem RunLeaseTiming.wp_proofSvc
    (wp_Run : ∀ [π : NetProtoGS] [ρ : RemoteGS], EtcdGrove.leasetiming.Run.spec (GF := GF) (hG := hG))
    (wp_Tally : EtcdGrove.leasetiming.Tally.spec (GF := GF) (hG := hG))
    (wp_String : EtcdGrove.leasetiming.Counts.String.spec (GF := GF) (hG := hG)) :
    RunLeaseTiming.specSvc (GF := GF) (hG := hG) := by
  intro π ρ U libState Eapp P nodes ns caches ops maxTTL hlaw hE hrb hlen hops hmul
  wp_start as Hpre
  ihave #Plt : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_Run U libState Eapp P nodes ns caches ops maxTTL hlaw hE hrb hlen hops hmul $$ [Hpre]
    as %sl %hs ⟨#Hh, #Hio, %Hr⟩
  · iframe
  (try wp_auto)
  wp_apply wp_Tally _ sl hs DFrac.discard caches as %n -
  · iframe #
    ipureintro
    exact Hr.2
  wp_apply wp_String n as %s -
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
