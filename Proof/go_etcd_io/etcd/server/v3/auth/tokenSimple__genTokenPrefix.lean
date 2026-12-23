/- Ordinary authentication projects the shared prefix-generator contract. -/
module
public import Spec.go_etcd_io.etcd.server.v3.auth.tokenSimple__genTokenPrefix
public import Proof.go_etcd_io.etcd.server.v3.auth.PrefixTrust

@[expose] public section

noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

theorem auth.tokenSimple.genTokenPrefix.wp_proof :
    auth.tokenSimple.genTokenPrefix.spec (GF := GF) (hG := hG) := by
  obtain ⟨state, halloc, hcall⟩ := auth.prefix.method_spec
    go_etcd_io.etcd.server.v3.auth.tokenSimple.genTokenPrefix.impl
    (auth.tokenSimple.genTokenPrefix.implOk (GF := GF) (hG := hG))
  intro p
  iintro %Φ #Hpkg HΦ
  icases auth.authErrVar_of_init .authFailed $$ Hpkg with ⟨%e, #He⟩
  simp only [auth.AuthErr.var]
  iapply fupd_wp
  imod halloc ⊤ with ⟨%γ, #Hstate⟩
  imodintro
  iapply hcall p γ e
  · iframe Hpkg He Hstate
  inext; iintro %s %err Hres
  iapply HΦ
  icases Hres with (⟨%h, -⟩ | %h)
  · ileft; ipureintro; exact ⟨h.2, (auth.prefix.words_ok s 16 h.1).2, Nat.le_of_eq (auth.prefix.words_ok s 16 h.1).1⟩
  · iright; iunfold auth.authErrOf; iexists e
    simp only [auth.AuthErr.var]; iframe He
    ipureintro; exact h.2

end Perennial.EtcdGrove
