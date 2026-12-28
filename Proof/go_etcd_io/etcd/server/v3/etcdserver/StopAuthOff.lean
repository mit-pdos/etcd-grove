/-
**The auth store's share of the backend at the stop** (no-mode N3 m5a, 2026-12-06, design (c); #102 item 6, 2026-12-22, at
any auth setting): once `authStore.Close` has run, no check reads the backend, so the realization's share of the open token
comes home (`stop_authRetire`, `stop_authRelease`), which `Cleanup`'s `backend.Close` needs with the apply thread's
(`authOpenM_join`). Lean-first. (Until 2026-12-24 also two lemmas on the setting `false` alone, `authOwn_capped'` and
`authOwn_disabled`, unused since `stop_authRetire`.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StoreLatest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The auth store's backend retired at the stop** (#102 item 6, 2026-12-22, at any auth setting; until then
`stop_authOpen`, at the setting `false` only, which closed the store off with no `Close`): the apply thread has stopped,
so its history (`authOwn`, at the latest state `st`, of revision at least 1), its write side on the backend `T`
(`authWHeld`) and its publication quarter, with what an install keeps (`authInstallPre`), give what `authStore.Close`
takes (`closeIn`), the retired token, and an observation `RL` of `d`'s auth buckets at `st` that outlives the backend's
`Close`. -/
theorem stop_authRetire [authSem : go_etcd_io.etcd.server.v3.auth.Assumptions] (γa : auth.AuthNames)
    (hs : List auth.AuthState) (st : auth.AuthState) (stl : Loc) (T : auth.AuthBkNames) (d : mvcc.KBReal)
    (RD : IProp GF) (hl : hs.getLast? = some st) (h1 : 1 ≤ st.revision) (G : Prop := True) :
    auth.authOwn (.on γa) hs ∗ auth.authWHeld γa T ∗ auth.authPubTok γa ∗ authInstallPre stl γa T d RD G
      ={⊤}=∗ auth.closeIn (.on γa) T ∗ auth.authRetired T ∗
        ∃ RL : IProp GF, RL ∗
          □ (∀ r : GMap GoString backend.BktData, RL -∗ backend.rbOwn d.γB r -∗
              ⌜authBucketsAt st r⌝ ∗ RL ∗ backend.rbOwn d.γB r) := by
  iintro ⟨Ho, HW, Hpt, #Hins⟩
  iunfold auth.authOwn at Ho
  icases Ho with ⟨Hh, -⟩
  iunfold authInstallPre at Hins
  icases Hins with ⟨-, -, -, #Hlend, -⟩
  iunfold authBkLend at Hlend
  icases Hlend with ⟨-, #Hret⟩
  iunfold auth.authWHeld at HW
  icases HW with ⟨HT, Hb⟩
  imod Hret $$ %hs %st %hl %h1 HT Hpt Hh with ⟨Hh, Hretd, HRL⟩
  imodintro
  simp only [auth.closeIn]
  icases HRL with ⟨%RL, HRL, #Hob⟩
  iframe Hb Hretd
  iexists RL
  iframe HRL Hob

/-- **The backend's open share home** (#102 item 6, 2026-12-22), for the backend's `Close`: from the retired token and the
currency `authStore.Close` gave back (`closeOut`: no check reads the backend, or ever will). -/
theorem stop_authRelease [authSem : go_etcd_io.etcd.server.v3.auth.Assumptions] (γa : auth.AuthNames)
    (stl : Loc) (T : auth.AuthBkNames) (d : mvcc.KBReal) (RD : IProp GF) (G : Prop := True) :
    authInstallPre stl γa T d RD G ∗ auth.authRetired T ∗ auth.closeOut (.on γa) T
      ={⊤}=∗ backend.bOpen d.γB authOpenQ := by
  iintro ⟨#Hins, Hr, Hc⟩
  iunfold authInstallPre at Hins
  icases Hins with ⟨#Hlife, -⟩
  iunfold auth.authBkLife at Hlife
  icases Hlife with ⟨-, #Hrel, -⟩
  simp only [auth.closeOut]
  imod Hrel $$ [$Hr $Hc] with ⟨HK, -⟩
  imodintro; iexact HK

end defs

end EtcdGrove
end Perennial
