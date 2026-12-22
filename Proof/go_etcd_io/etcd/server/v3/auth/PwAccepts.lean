/-
**What an accepted login says of the auth state** (#101 item 6's old-password check): `loginOk st u pw`,
of the store's state `st`, is what `CheckPassword(u, pw)` succeeding, or the store answering
`ErrAuthNotEnabled`, shows of `st`. Pure; the client's refutation of a changed password is
`loginOk_refused`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Steps
public import Proof.golang_org.x.crypto.bcrypt.NoCollision

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace auth

/-- **The login `(u, pw)` is good at the auth state `st`**: auth is off, or `u` is a user whose stored
password, when the state knows its bytes (`AuthState.pws`), bcrypt accepts `pw` for. -/
def loginOk (st : AuthState) (u pw : GoString) : Prop :=
  st.enabled = false ∨
    ((st.users !! u).isSome ∧ ∀ h, st.pws !! u = some h → bcrypt.verdictBy bcrypt.rawHash h pw True)

/-- **A changed password does not log in**: with auth on and `u`'s stored password a hash of `q`, the
login with `p`, which does not collide with `q`, is not good. -/
theorem loginOk_refused {st : AuthState} {u p q : GoString} {h : List w8} (hen : st.enabled = true)
    (hk : st.pws !! u = some h) (hh : bcrypt.isHashOf h q) (hn : bcrypt.NoCollision p q) :
    ¬ loginOk st u p := by
  rintro (he | ⟨-, hv⟩)
  · rw [hen] at he; cases he
  · exact bcrypt.refused_of_noCollision hn hh (hv h hk) trivial

end auth
end EtcdGrove
end Perennial
