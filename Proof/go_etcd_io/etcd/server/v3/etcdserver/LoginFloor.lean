/-
**A login good at the floor of a read index** (#101 item 6's old-password check): what
`EtcdServer.Authenticate` says of the auth state its `CheckPassword` read, in the terms of a linearizable
read's auth check (`authFloorAt`, `ReadOn.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.auth.PwChecked

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The login `(u, pw)` was good at a state no older than the committed log through `c` left**
(persistent): at an index `m` with a floor of `c` (`authFloorAt`), `auth.loginOkFrom`. -/
def loginFloorAt (M : auth.AuthMode) (γr : ReadNames) (c : w64) (u pw : GoString) : IProp GF :=
  iprop(∃ m : Nat, authFloorAt M γr c m ∗ auth.loginOkFrom M m u pw)

instance loginFloorAt_persistent (M : auth.AuthMode) (γr : ReadNames) (c : w64) (u pw : GoString) :
    Persistent (loginFloorAt (GF := GF) M γr c u pw) := by
  unfold loginFloorAt; infer_instance

/-- `loginFloorAt` when `err` is `nil` or `ErrAuthNotEnabled`. -/
def loginFloorIf (M : auth.AuthMode) (γr : ReadNames) (c : w64) (u pw : GoString) (err : GoInterface) :
    IProp GF :=
  iprop(□ ((⌜err = GoInterface.nil⌝ ∨ auth.authErrOf .authNotEnabled err) -∗ loginFloorAt M γr c u pw))

instance loginFloorIf_persistent (M : auth.AuthMode) (γr : ReadNames) (c : w64) (u pw : GoString)
    (err : GoInterface) : Persistent (loginFloorIf (GF := GF) M γr c u pw err) := by
  unfold loginFloorIf; infer_instance

theorem loginFloorIf_of (M : auth.AuthMode) (γr : ReadNames) (c : w64) (m : Nat) (u pw : GoString)
    (e err : GoInterface) (he : e = GoInterface.nil ∨ e = err) :
    authFloorAt (GF := GF) M γr c m ∗ auth.loginOkIf M m u pw e ⊢ loginFloorIf M γr c u pw err := by
  unfold loginFloorIf loginFloorAt auth.loginOkIf
  iintro ⟨#Hf, #H⟩ !> #He
  iexists m
  iframe Hf
  iapply H
  rcases he with rfl | rfl
  · ileft; ipureintro; rfl
  · iexact He

end defs

end EtcdGrove
end Perennial
