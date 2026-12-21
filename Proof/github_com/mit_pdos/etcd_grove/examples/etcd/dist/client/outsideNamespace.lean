/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/outsideNamespace.lean`
(etcd-grove#100). Lean-first (no Rocq counterpart).

`newClient(eps)` (its error: `0, false`); the deferred `Close`; `countRange` of `[\x00, ns/)` and of
`[ns0, \x00)` with the share's read update (result `NsKeys`), each `0, false` on its failure; at a state
whose keys all lie under the namespace each counts none (`nsBelow_count`, `nsAbove_count`), so the sum
returned with `true` is `0`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.outsideNamespace
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.countRange
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Spec.go_etcd_io.etcd.client.v3.Client__Close
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeaseDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem nul_eq : (go!"\x00" : GoString) = [W8 0] := by decide

set_option maxHeartbeats 1600000 in
theorem outsideNamespace.wp_proof
    (wp_newClient : newClient.spec (GF := GF) (hG := hG))
    (wp_countRange : countRange.spec (GF := GF) (hG := hG))
    (wp_Close : EtcdGrove.Client.Close.spec (GF := GF) (hG := hG)) :
    outsideNamespace.spec (GF := GF) (hG := hG) := by
  intro π eps addrs hV Htb hpl hAs
  wp_start as ⟨Hlt, #Heps, #Hsh⟩
  iunfold nsReadShare at Hsh
  icases Hsh with ⟨%Γ, %Hauth, #Hms, #Hau⟩
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  -- `cli, err := newClient(eps)`
  wp_apply (wp_newClient eps addrs (Classical.choice hV) Htb hpl) $$ [$Hlt] as %cl %cerr ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, #Hnc, -, #Hnp, -⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ; iframe Hlt
    ipureintro; intro h; cases h
  subst Hcerr
  ihave #Hcore := clientCoreAt_of_new cl addrs (Classical.choice hV) $$ [Hnc Hnp]
  · iframe #
  ihave ⟨%api, #Hkc⟩ := kvClient_of_new cl addrs (Classical.choice hV) Γ $$ [Hnc Hnp Hms]
  · iframe #
  (try wp_auto)
  -- `below, ok := countRange(cli, "\x00", Namespace)`
  wp_apply (wp_countRange cl api addrs (Classical.choice hV) Γ go!"\x00" go!"ns/"
      (fun σ => iprop(⌜NsKeys σ⌝)) Hauth (by decide) hAs) $$ [Hlt] as %below %ok1 ⟨Hlt, Hb⟩
  · iframe Hlt
    iframe #
  icases Hb with (%Hok1 | ⟨%Hok1, %σ1, %Hns1, %Hb1⟩)
  · subst Hok1
    (try wp_auto)
    wp_apply wp_Close as %ce -
    · iframe #
    (try wp_auto)
    iapply HΦ; iframe Hlt
    ipureintro; intro h; cases h
  subst Hok1
  have hb0 : below = W64 0 := by
    rw [Hb1, nul_eq]
    exact nsBelow_count σ1 Hns1
  subst hb0
  (try wp_auto)
  -- `above, ok := countRange(cli, NamespaceEnd, "\x00")`
  wp_apply (wp_countRange cl api addrs (Classical.choice hV) Γ go!"ns0" go!"\x00"
      (fun σ => iprop(⌜NsKeys σ⌝)) Hauth (by decide) hAs) $$ [Hlt] as %above %ok2 ⟨Hlt, Ha⟩
  · iframe Hlt
    iframe #
  icases Ha with (%Hok2 | ⟨%Hok2, %σ2, %Hns2, %Ha2⟩)
  · subst Hok2
    (try wp_auto)
    wp_apply wp_Close as %ce -
    · iframe #
    (try wp_auto)
    iapply HΦ; iframe Hlt
    ipureintro; intro h; cases h
  subst Hok2
  have ha0 : above = W64 0 := by
    rw [Ha2, nul_eq]
    exact nsAbove_count σ2 Hns2
  subst ha0
  (try wp_auto)
  wp_apply wp_Close as %ce -
  · iframe #
  (try wp_auto)
  iapply HΦ; iframe Hlt
  ipureintro; intro _; rfl

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
