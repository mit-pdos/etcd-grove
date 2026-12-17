/- The installed auth store and source used by the expiry worker. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__WithRootOn

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

def srvRootAuth (s : Loc) (γa : auth.AuthNames) : IProp GF :=
  iprop(∃ st : Loc, srvAuthStoreAddr s ↦□ auth.authIface st ∗ auth.rootStore st γa ∗
    auth.rootSource γa.tok)

instance (s : Loc) (γa : auth.AuthNames) : Persistent (srvRootAuth (GF := GF) s γa) := by
  unfold srvRootAuth; infer_instance

/-- Carry the root resources even where the server contract hides the auth names. -/
def srvRootAuthAt (s : Loc) (M : auth.AuthMode) : IProp GF :=
  iprop(□ ∀ γa : auth.AuthNames, ⌜M = .on γa⌝ -∗ srvRootAuth s γa)

instance (s : Loc) (M : auth.AuthMode) : Persistent (srvRootAuthAt (GF := GF) s M) := by
  unfold srvRootAuthAt; infer_instance

theorem srvRootAuthAt_intro (s : Loc) (M : auth.AuthMode) (γa : auth.AuthNames) (h : M = .on γa) :
    srvRootAuth (GF := GF) s γa ⊢ srvRootAuthAt s M := by
  subst M
  unfold srvRootAuthAt
  iintro #H !> %γ %he
  cases he
  iexact H

theorem srvRootAuth_pack (s : Loc) (γa : auth.AuthNames) (M : auth.AuthMode)
    (tp st : GoInterface) (hm : M = .on γa) :
    srvAuthStoreAddr s ↦□ st ∗
      (∃ p : Loc, ⌜p ≠ null ∧ tp = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.auth.tokenSimple.ty) #p⌝ ∗
        auth.simpleOk p γa.tok γa.fresh) ∗
      (∃ (stp : Loc) (R : IProp GF), ⌜st = auth.authIface stp⌝ ∗
        auth.aF go!"tokenProvider" stp ↦□ tp ∗ auth.authInv stp R M) ∗
      auth.rootSource γa.tok ⊢ srvRootAuth (GF := GF) s γa := by
  subst M
  iintro ⟨#Hst, ⟨%p, %hp, #Hok⟩, ⟨%stp, %R, %hs, #Htp, #Hinv⟩, #Hsrc⟩
  obtain ⟨hp, rfl⟩ := hp
  subst st
  iunfold srvRootAuth; iexists stp; iframe Hst Hsrc
  iunfold auth.rootStore; isplitl []
  · iexists R; iexact Hinv
  iexists p; iframe Htp Hok; ipureintro; exact hp

end Perennial.EtcdGrove
