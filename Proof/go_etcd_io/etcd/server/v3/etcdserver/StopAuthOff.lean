/-
**The stop's closing of an auth store that never enabled auth** (no-mode N3 m5a, 2026-12-06, design (c);
`notes/specs-only/ledger.md`, "`auth.authStore.lockedReadTx.spec`/..."; OK coordinator-E #84
7462969780). At the deployment's auth setting `false` (`γr.kv.au = false`, the stop's scope), every
state the store's history records is disabled (`authOwn_disabled`: the history is below the cap,
which the tie keeps at a committed log's, along which no `AuthEnable` has committed), so the store
can be closed off (`auth.authRd_abandon_off`) without any reader's ticket: the backend's lifecycle
gives the realization's share of the open token back (`stop_authOpen`), which `Cleanup`'s
`backend.Close` needs with the apply thread's (`authOpenM_join`). Lean-first.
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

/-- `auth.authOwn_capped`, without the auth package's assumptions (which that file's section
includes in every theorem, unused). -/
theorem authOwn_capped' (st : Loc) (R : IProp GF) (γa : auth.AuthNames) (hs : List auth.AuthState)
    (E : CoPset) (hE : ↑(nroot.@"authRev") ⊆ E) :
    auth.authInv (GF := GF) st R (.on γa) ∗ auth.authOwn (.on γa) hs ={E}=∗
      auth.authOwn (.on γa) hs ∗ auth.capLb γa hs := by
  iintro ⟨#Hinv, Ho⟩
  iunfold auth.authOwn at Ho
  icases Ho with ⟨Hh, Hcur⟩
  iunfold auth.authHistHalf at Hh
  icases Hh with ⟨Hh, %Hpk⟩
  iunfold auth.authInv at Hinv
  icases Hinv with ⟨-, #Hrev, -⟩
  iinv Hrev with Hi Hclose
  iunfold auth.revInv at Hi
  icases Hi with ⟨%r, >Hr, Hv, >Hc, Hf⟩
  iunfold auth.revCur at Hc
  icases Hc with ⟨%stc, Hc, %Hrc, %hh, Hq, #Hcl⟩
  iunfold auth.authHistRev at Hq
  ihave %Hag := monoListAuthOwn_agree γa.hist _ _ hs hh $$ Hh Hq
  obtain ⟨-, rfl⟩ := Hag
  imod Hclose $$ [Hr Hv Hc Hq Hf] with -
  · inext; iunfold auth.revInv; iexists r; iframe Hr Hv Hf
    iunfold auth.revCur; iexists stc; iframe Hc; isplitr
    · ipureintro; exact Hrc
    · iexists hs; iunfold auth.authHistRev; iframe Hq Hcl
  imodintro
  iframe Hcl
  iunfold auth.authOwn
  isplitl [Hh]
  · iunfold auth.authHistHalf; iframe Hh; ipureintro; exact Hpk
  iexact Hcur

/-- **At the deployment's auth setting `false`, the store's history is disabled**
(`authStateAt_disabled`'s argument, for the admin side's whole history): the history is below the cap
(`authOwn_capped'`), which the tie keeps at the history of a committed log (`authHistTie`), a prefix
of the KV invariant's log, along which no `AuthEnable` has committed (`kvInv`'s
`γk.au = false → noAdminAbove`). -/
theorem authOwn_disabled (E : apply.AEnv GF) (γr : ReadNames) (γa : auth.AuthNames)
    (hs : List auth.AuthState) (hγa : E.authMode = .on γa) (hau : γr.kv.au = false) :
    srvRaftLogInv γr.raft ∗ kvInv γr.raft γr.kv ∗ authHistTie E γr ∗ auth.authOwn (.on γa) hs
      ={⊤}=∗ auth.authOwn (.on γa) hs ∗ ⌜∀ st ∈ hs, st.enabled = false⌝ := by
  have hT : ∀ (N : Namespace), (↑N : CoPset) ⊆ ⊤ := fun _ _ _ => CoPset.mem_full
  unfold authHistTie
  rw [hγa]
  iintro ⟨#Hrl, #Hkv, ⟨⟨%stl, %R, #Hinv⟩, #Htinv⟩, Ho⟩
  imod authOwn_capped' stl R γa hs ⊤ (hT _) $$ [Hinv Ho] with ⟨Ho, #HC⟩
  · iframe Hinv Ho
  iinv Htinv with Hi Hclose
  icases Hi with ⟨%A₀, >#HA₀, >Hcap⟩
  ihave %p1 := auth.capAuth_lb_prefix γa _ hs $$ [$Hcap $HC]
  imod Hclose $$ [Hcap] with -
  · inext; iexists A₀; iframe HA₀; iexact Hcap
  imod srvReqLogLb_of_rlogLb γr.raft ⊤ (hT _) A₀ $$ Hrl HA₀ with ⟨%L₀, #HL₀, %heqv⟩
  iunfold kvInv at Hkv
  icases Hkv with ⟨#Hki, -⟩
  have HkvM := kvMainN_sub_of (hT kvN)
  iinv Hki with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  ihave ⟨HL, %Hp⟩ := srvReqLogLb_prefix γr.raft L L₀ $$ [HL HL₀]
  · iframe HL HL₀
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  iframe Ho
  ipureintro
  obtain ⟨-, -, -, hc, -, -, -, -, -, hnae⟩ := Hok
  have he : admStates γr.kv A₀ = admStates γr.kv L₀ := admStates_eqv γr.raft γr.kv A₀ L₀ heqv hc
  have hall : ∀ x ∈ auth.bootState :: admStates γr.kv A₀, x.enabled = false := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · rw [he] at hx
      exact admStates_disabled γr.kv L₀
        (noAuthEnable_sub _ (fun m hm => Hp.subset hm) (noAuthEnable_of_noAdminAbove _ _ (hnae hau))) x hx
  intro st hst
  obtain ⟨t, ht⟩ := p1
  exact hall st (by rw [← ht]; exact List.mem_append_left _ hst)

/-- **The store closed off at the stop** (design (c)): at the deployment's auth setting `false`, the
apply thread's history (`authOwn`, at the latest state `st`, of revision at least 1), its write side on
the backend `T` (`authWHeld`), its publication quarter and what an install keeps (`authInstallPre`: the
lifecycle at the realization's share, the currency's invariant and the retirement keeping the
observation) give the realization's share of `d`'s open token back (`authOpenQ`), with no reader's
ticket (`auth.authRd_abandon_off`: the history, every state disabled, closes the currency's invariant
off), and an observation `RL` of `d`'s auth buckets at `st` that outlives the backend's `Close`
(`authBkLend`'s retirement: the backend retired has no writer). The tie, the KV and raft-log
invariants are the server's. -/
theorem stop_authOpen [authSem : go_etcd_io.etcd.server.v3.auth.Assumptions] (E : apply.AEnv GF) (γr : ReadNames) (γa : auth.AuthNames)
    (hs : List auth.AuthState) (st : auth.AuthState) (stl : Loc) (T : auth.AuthBkNames) (d : mvcc.KBReal)
    (RD : IProp GF) (hγa : E.authMode = .on γa) (hau : γr.kv.au = false) (hl : hs.getLast? = some st)
    (h1 : 1 ≤ st.revision) (G : Prop := True) :
    srvRaftLogInv γr.raft ∗ kvInv γr.raft γr.kv ∗ authHistTie E γr ∗ auth.authOwn (.on γa) hs ∗
        auth.authWHeld γa T ∗ auth.authPubTok γa ∗ authInstallPre stl γa T d RD G
      ={⊤}=∗ backend.bOpen d.γB authOpenQ ∗
        ∃ RL : IProp GF, RL ∗
          □ (∀ r : GMap GoString backend.BktData, RL -∗ backend.rbOwn d.γB r -∗
              ⌜authBucketsAt st r⌝ ∗ RL ∗ backend.rbOwn d.γB r) := by
  iintro ⟨#Hrl, #Hkv, #Htie, Ho, HW, Hpt, #Hins⟩
  imod authOwn_disabled E γr γa hs hγa hau $$ [Ho] with ⟨Ho, %hdis⟩
  · iframe Hrl Hkv Htie Ho
  iunfold auth.authOwn at Ho
  icases Ho with ⟨Hh, -⟩
  iunfold authInstallPre at Hins
  icases Hins with ⟨#Hlife, -, -, #Hlend, #Hci⟩
  iunfold authBkLend at Hlend
  icases Hlend with ⟨-, #Hret⟩
  iunfold auth.authWHeld at HW
  icases HW with ⟨HT, Hb⟩
  imod Hret $$ %hs %st %hl %h1 HT Hpt Hh with ⟨Hh, Hretd, HRL⟩
  imod (auth.authRd_abandon_off γa T (backend.bOpen d.γB authOpenQ)) $$ Hci [Hh] Hb Hretd Hlife with HO
  · iunfold auth.authHistOff
    iexists hs
    iframe Hh
    ipureintro; exact hdis
  imodintro
  isplitl [HO]
  · iexact HO
  iexact HRL

end defs

end EtcdGrove
end Perennial
