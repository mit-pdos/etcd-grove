/- Keep one prefix source for every internal assignment by this provider.
The same token authority also receives committed client tokens. -/
module
public import Proof.go_etcd_io.etcd.server.v3.auth.RootIssuer
public import Proof.go_etcd_io.etcd.server.v3.auth.PrefixTrust
public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.auth

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

def rootSource (g : GName) : IProp GF :=
  iprop(□ ∀ p : Loc,
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth }}
      (App (Val (p @!! go.GoType.PointerType tokenSimple.ty @!! go!"genTokenPrefix")) (Val #()))
    {{ (pre : GoString) (err : GoInterface), RET (PairV #pre #err);
      (⌜tokPrefixOk pre ∧ err = .nil⌝ ∗
        ghostMapElem g (simpleTok pre (W64 0)) (DFrac.own 1) go!"root") ∨
      ⌜err ≠ GoInterface.nil⌝ }})

instance (g : GName) : Persistent (rootSource (GF := GF) g) := by unfold rootSource; infer_instance

/-- Allocate before installing the token registry. The registry ties
`γp` to the provider's authority `g` via `rootIssuer`. -/
theorem rootSource_alloc (E : CoPset) :
    ⊢ |={E}=> ∃ γp, □ ∀ g : GName, rootIssuer (GF := GF) g γp -∗ rootSource g := by
  obtain ⟨state, halloc, hcall⟩ := prefix.method_spec
    go_etcd_io.etcd.server.v3.auth.tokenSimple.genTokenPrefix.impl
    (tokenSimple.genTokenPrefix.implOk (GF := GF) (hG := hG))
  imod halloc E with ⟨%γp, #Hstate⟩
  imodintro; iexists γp
  unfold rootIssuer rootSource
  iintro !> %g #Hi !> %p %Φ !> #Hpkg HΦ
  icases authErrVar_of_init .authFailed $$ Hpkg with ⟨%e, #He⟩
  simp only [AuthErr.var]
  iapply wp_fupd
  iapply hcall p γp e
  · iframe Hpkg He Hstate
  inext; iintro %s %err Hres
  icases Hres with (⟨%h, Hf⟩ | %h)
  · imod Hi $$ %s Hf with Ht
    imodintro; iapply HΦ; ileft; iframe Ht
    ipureintro; exact ⟨(prefix.words_ok s 16 h.1).2, h.2⟩
  · imodintro; iapply HΦ; iright
    ipureintro; rw [h.2]; simp

end Perennial.EtcdGrove.auth
