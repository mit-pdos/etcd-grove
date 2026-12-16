/-
**The KV invariant fixes the auth layer off** (the auth plan's E2p, 2026-10-26; `notes/decisions.md`,
"E2p of the auth plan"): `kvInvOff` keeps `γk.ch0 = alarmChain false false false`, so a caller that
also takes `γk.ch0 = alarmChain true false false` (`NewServer.specM true`'s premise, with
`kvInvOff` in its precondition) has an unsatisfiable precondition: `server_new_auth_on` was vacuous
until the KV invariant was stated for the mode `on`. Since E2w (2026-10-26, `ServerOn.lean`)
`NewServer.specM on` takes `kvInv` (`kvInv` at `on = true`, which agrees with its start chain:
`kvInvOn_ch0`, and is allocatable at the bootstrap log: `kvInvOn_alloc_boot`), so the finding no
longer applies to it; kept as the check that `kvInvOff` itself is mode-`off` only.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeAppend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std go_etcd_io.etcd.server.v3.etcdserver

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The KV invariant's start chain has the auth layer off.** -/
theorem kvInv_ch0_off (γ : ServerRaftNames) (γk : KVNames) :
    ⊢ kvInvOff (GF := GF) γ γk ={⊤}=∗ ⌜γk.ch0 = apply.alarmChain false false false⌝ := by
  iintro #Hinv
  iunfold kvInvOff at Hinv
  icases Hinv with ⟨#Hinv, #HinvSh, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ HG] with -
  · inext; iexists L; iframe HL Hσ Hw HG; ipureintro; exact Hok
  imodintro
  ipureintro
  exact Hok.2.2.2.1

/-- **`kvInvOff` with a mode-`on` start chain is unsatisfiable**: its start chain and the premise
`ρ.rd.kv.ch0 = alarmChain true false false` disagree on the auth layer. (Until E2w,
`NewServer.specM true` took both, so its precondition was unsatisfiable; it takes `kvInv`
since.) -/
theorem kvInv_ch0_on_false (γ : ServerRaftNames) (γk : KVNames)
    (h : γk.ch0 = apply.alarmChain true false false) :
    ⊢ kvInvOff (GF := GF) γ γk ={⊤}=∗ False := by
  iintro #Hinv
  imod kvInv_ch0_off γ γk $$ Hinv with %h0
  ipureintro
  have := congrArg apply.Chain.authOn (h.symm.trans h0)
  simp at this

end lemmas

end EtcdGrove
end Perennial
