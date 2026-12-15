/-
**A simple token's binding at the committed log, fillers counted** (#84, coordinator-E 7726913306, Part T2; the
ledger's 2026-12-15 entries). Lean-first.

`tokLogD γl t u` (`TokLog.lean`) binds a token to the cluster's *requested* log, whose entries are renumbered
without raft's fillers; a real token's index is the *physical* one (a leader's empty entry counts: raft
`raft.go:997-999`, the deferred `SetConsistentIndex` of `server.go:1981-1990`, `apply/backend.go:158`), so after an
election no member meets `tokLogD` (codex-1's `tokLogD_after_filler`). `tokCmtD cl t u` binds it to the full committed
log of the raft cluster `cl` instead, at the token's index as a position:

- `tokCmtD_of_srvRLogLb`: **the index is physical.** The entry `m` a member applies, closing a committed prefix
  `L ++ [m]` (`srvRLogLb`, whose indices are consecutive after `ai0 = pre.length`, fillers included), is the
  committed log's entry at position `m.index - 1`, so its token `simpleTok am.simpleToken (tokIdxOf m)` is bound by
  `tokCmtD` (as `srvRLogLb_ciPair` binds the consistent-index pair).
- `tokCmtD_agree`: two bindings of a token at one cluster name the same user (`isCommittedLogLb_agree`).
- `tokCmtD_agree_gens`: **across crash generations.** A generation's raft names are the cluster's up to the storage
  registry (`{ γ with reg := r }`, `RestartIdentityLinked.lean`), so its committed log is at the same `Cluster`:
  tokens two generations issued at one index name the same user.

Definitions and pure-over-the-log lemmas only; no member fact, no axiom.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.TokLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- Entry `e` of the committed log is an `Authenticate` of `am` (`authnEntry`, read off the index-free entry). -/
def authnEntryLE (e : LogEntry) (am : apply.AuthenticateModel) : Prop :=
  e.type = W32 0 ∧ e.data ≠ [] ∧ ∃ rq, apply.irrDecode e.data = some rq ∧ rq.authenticate = some am

theorem authnEntryLE_toLE (m : EntryModel) (am : apply.AuthenticateModel) :
    authnEntry m am ↔ authnEntryLE m.toLE am := Iff.rfl

end pure

section api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
/- The raft API's ghost classes only (`isCommittedLogLb`'s), so that heap-free text (the auth-on table, over
`GooseGlobalGS`) can state the binding. -/
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- **The token `t` is `u`'s by the committed log** (persistent): the committed log of the raft cluster `cl`
(fillers included) has, at position `idx` (the entry at physical index `idx + 1`), an `Authenticate` of `u` whose
prefix and `idx` make `t`, at an index `≥ 1` (`WithRoot`'s index-0 token is in no entry). -/
def tokCmtD (cl : Cluster) (t u : GoString) : IProp GF :=
  iprop(∃ (l : List LogEntry) (e : LogEntry) (am : apply.AuthenticateModel) (idx : w64),
    isCommittedLogLb cl l ∗
    ⌜1 ≤ uint.Z idx ∧ l[uint.nat idx]? = some e ∧ authnEntryLE e am ∧ am.name = u ∧
      t = auth.simpleTok am.simpleToken idx ∧ auth.tokShape t⌝)

instance tokCmtD_persistent (cl : Cluster) (t u : GoString) :
    Persistent (tokCmtD (GF := GF) cl t u) := by
  unfold tokCmtD; infer_instance

/-- A committed-log token's index is positive. -/
theorem tokIdxPos_of_tokCmtD (cl : Cluster) (t u : GoString) :
    tokCmtD (GF := GF) cl t u ⊢ ⌜auth.tokIdxPos t⌝ := by
  unfold tokCmtD
  iintro ⟨%l, %e, %am, %idx, -, %H⟩
  ipureintro
  obtain ⟨h1, -, -, -, ht, pre, idx', hpre, hok⟩ := H
  have hi : idx' = idx := auth.simpleTok_idx_inj _ _ _ _ (hpre.symm.trans ht)
  subst hi
  exact ⟨pre, idx', hpre, hok, h1⟩

/-- **Two bindings of a token at one cluster name the same user**: the token's index is a position of both
committed logs, which are prefixes of one another (`isCommittedLogLb_agree`). -/
theorem tokCmtD_agree (cl : Cluster) (t u u' : GoString) :
    tokCmtD (GF := GF) cl t u ∗ tokCmtD cl t u' ⊢ ⌜u = u'⌝ := by
  unfold tokCmtD
  iintro ⟨⟨%l, %e, %am, %idx, #Hl, %H⟩, ⟨%l', %e', %am', %idx', #Hl', %H'⟩⟩
  icases isCommittedLogLb_agree cl l l' $$ [$Hl $Hl'] with %Hag
  ipureintro
  obtain ⟨-, hl, ham, hu, ht, -⟩ := H
  obtain ⟨-, hl', ham', hu', ht', -⟩ := H'
  have hidx : idx = idx' := auth.simpleTok_idx_inj _ _ _ _ (ht.symm.trans ht')
  subst hidx
  have hee : e = e' := by
    rcases Hag with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hb := (List.getElem?_eq_some_iff.1 hl).1
      rw [List.getElem?_append_left hb, hl] at hl'
      exact Option.some.inj hl'
    · have hb := (List.getElem?_eq_some_iff.1 hl').1
      rw [List.getElem?_append_left hb, hl'] at hl
      exact (Option.some.inj hl).symm
  subst hee
  obtain ⟨-, -, rq, hd, ha⟩ := ham
  obtain ⟨-, -, rq', hd', ha'⟩ := ham'
  rw [hd] at hd'
  obtain rfl := Option.some.inj hd'
  rw [ha] at ha'
  obtain rfl := Option.some.inj ha'
  rw [← hu, ← hu']

/-- `tokShape` of a committed-log token. -/
theorem tokShape_of_tokCmtD (cl : Cluster) (t u : GoString) :
    tokCmtD (GF := GF) cl t u ⊢ ⌜auth.tokShape t⌝ := by
  unfold tokCmtD
  iintro ⟨%l, %e, %am, %idx, -, %H⟩
  ipureintro; exact H.2.2.2.2.2

/-- **The binding at a view's cluster** (`DistView.cl : Option Cluster`, #84 T2 (a′)): the view names a cluster and
the token is bound at its committed log; at a view with no cluster (`none`, a start that allocates none) no token is
bound. -/
def tokCmtV (cl : Option Cluster) (t u : GoString) : IProp GF :=
  iprop(∃ c : Cluster, ⌜cl = some c⌝ ∗ tokCmtD c t u)

instance tokCmtV_persistent (cl : Option Cluster) (t u : GoString) :
    Persistent (tokCmtV (GF := GF) cl t u) := by
  unfold tokCmtV; infer_instance

theorem tokCmtV_some (c : Cluster) (t u : GoString) :
    tokCmtD (GF := GF) c t u ⊢ tokCmtV (some c) t u := by
  unfold tokCmtV
  iintro #H
  iexists c
  iframe H
  ipureintro; rfl

theorem tokIdxPos_of_tokCmtV (cl : Option Cluster) (t u : GoString) :
    tokCmtV (GF := GF) cl t u ⊢ ⌜auth.tokIdxPos t⌝ := by
  unfold tokCmtV
  iintro ⟨%c, -, #H⟩
  iapply tokIdxPos_of_tokCmtD; iexact H

theorem tokShape_of_tokCmtV (cl : Option Cluster) (t u : GoString) :
    tokCmtV (GF := GF) cl t u ⊢ ⌜auth.tokShape t⌝ := by
  unfold tokCmtV
  iintro ⟨%c, -, #H⟩
  iapply tokShape_of_tokCmtD; iexact H

/-- Two bindings of a token at one view name the same user. -/
theorem tokCmtV_agree (cl : Option Cluster) (t u u' : GoString) :
    tokCmtV (GF := GF) cl t u ∗ tokCmtV cl t u' ⊢ ⌜u = u'⌝ := by
  unfold tokCmtV
  iintro ⟨⟨%c, %hc, #H⟩, ⟨%c', %hc', #H'⟩⟩
  rw [hc] at hc'
  obtain rfl := Option.some.inj hc'
  iapply (tokCmtD_agree c t u u')
  iframe H H'

/-- **The namespace of the local generation's token registry** (#92 7728853931, 2026-12-15): disjoint from
`srvRaftN`, `kvN`, `grpcConnN`, `authTieN` (all `nroot .@ _` with other strings). -/
def tokCmtN : Namespace := nroot .@ "tok_cmt"

/-- **R1 for one generation, per token** (#92 7728853931/7728933295, 2026-12-15; the apply side produces it): a token
the generation's auth names `γa` issued, at an index `≥ 1`, is bound at the view's committed log, under an update at
any mask holding `tokCmtN`. Per token (only issued tokens; no universal claim over a held authority, so consistent
with `R1At_incompatible`). Consumed where the member checks a request's token (a WP: an update is available), not at
an atomic update's commit. -/
def R1Upd (γa : auth.AuthNames) (cl : Option Cluster) : IProp GF :=
  iprop(□ ∀ (E : CoPset) (t u : GoString), ⌜(↑tokCmtN : CoPset) ⊆ E⌝ -∗ auth.tokIssued γa t u -∗
    ⌜auth.tokIdxPos t⌝ ={E}=∗ tokCmtV cl t u)

instance R1Upd_persistent (γa : auth.AuthNames) (cl : Option Cluster) :
    Persistent (R1Upd (GF := GF) γa cl) := by
  unfold R1Upd; infer_instance

end api

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The index is physical**: the `Authenticate` entry `m` closing a committed prefix `L ++ [m]` of a member
(`srvRLogLb`: raft's committed log `pre ++ L ++ [m]`, indices consecutive after `ai0 = pre.length`, fillers
included) binds its token, `am.simpleToken` at the consistent index the apply reads (`tokIdxOf m`, the previous
entry's index), at the member's raft cluster. -/
theorem tokCmtD_of_srvRLogLb (γ : ServerRaftNames) (L : List EntryModel) (m : EntryModel)
    (am : apply.AuthenticateModel) (hai : uint.Z γ.ai0 = γ.pre.length) (hm : authnEntry m am)
    (h1 : 1 ≤ uint.Z (tokIdxOf m)) (hsh : auth.tokShape (auth.simpleTok am.simpleToken (tokIdxOf m))) :
    srvRLogLb (GF := GF) γ (L ++ [m]) ⊢
      tokCmtD γ.raft.cl (auth.simpleTok am.simpleToken (tokIdxOf m)) am.name := by
  unfold srvRLogLb tokCmtD
  iintro ⟨#HL, %hW⟩
  have hmi := (hW L.length m (by simp)).1
  have hpos : (0 : Int) ≤ uint.Z γ.ai0 := by word
  have hti : uint.Z (tokIdxOf m) = uint.Z m.index - 1 := by
    unfold tokIdxOf
    have : uint.Z m.index < 2 ^ 64 := by word
    word
  have hidx : uint.nat (tokIdxOf m) = γ.pre.length + L.length := by
    have hn : (uint.nat (tokIdxOf m) : Int) = uint.Z (tokIdxOf m) := by word
    omega
  iexists (srvLE γ (L ++ [m])), m.toLE, am, tokIdxOf m
  iframe HL
  ipureintro
  refine ⟨h1, ?_, (authnEntryLE_toLE m am).1 hm, rfl, rfl, hsh⟩
  rw [hidx]
  simp [srvLE]

/-- **Across crash generations**: the raft names of a generation are the cluster's up to its storage registry
(`{ γ with reg := r }`, the restart's `RestartIdentityLinked.lean`; a first start's at `γ` itself), so the
committed log a generation binds a token at is the cluster's. -/
theorem tokCmtD_gen (γ : SrvRaft) (r : GName) (t u : GoString) :
    tokCmtD (GF := GF) ({ γ with reg := r } : SrvRaft).cl t u ⊣⊢ tokCmtD γ.cl t u := .rfl

/-- **Two generations' tokens at one index name the same user**: generation 1 (raft names `{ γ with reg := r1 }`)
and generation 2 (`{ γ with reg := r2 }`), each applying an `Authenticate` that closes one of its committed prefixes,
issue tokens at the same index only for the same user. -/
theorem tokCmtD_agree_gens (γ : SrvRaft) (r1 r2 : GName) (pre1 pre2 : List EntryModel) (a1 a2 : w64)
    (L1 L2 : List EntryModel) (m1 m2 : EntryModel) (am1 am2 : apply.AuthenticateModel)
    (hai1 : uint.Z a1 = pre1.length) (hai2 : uint.Z a2 = pre2.length)
    (hm1 : authnEntry m1 am1) (hm2 : authnEntry m2 am2)
    (h1 : 1 ≤ uint.Z (tokIdxOf m1)) (h2 : 1 ≤ uint.Z (tokIdxOf m2))
    (hs1 : auth.tokShape (auth.simpleTok am1.simpleToken (tokIdxOf m1)))
    (hs2 : auth.tokShape (auth.simpleTok am2.simpleToken (tokIdxOf m2)))
    (ht : auth.simpleTok am1.simpleToken (tokIdxOf m1) = auth.simpleTok am2.simpleToken (tokIdxOf m2)) :
    srvRLogLb (GF := GF) ⟨{ γ with reg := r1 }, pre1, a1⟩ (L1 ++ [m1]) ∗
      srvRLogLb ⟨{ γ with reg := r2 }, pre2, a2⟩ (L2 ++ [m2]) ⊢ ⌜am1.name = am2.name⌝ := by
  have e1 := tokCmtD_of_srvRLogLb (GF := GF) ⟨{ γ with reg := r1 }, pre1, a1⟩ L1 m1 am1 hai1 hm1 h1 hs1
  rw [ht] at e1
  iintro ⟨#H1, #H2⟩
  ihave #T1 := e1 $$ H1
  ihave #T2 := tokCmtD_of_srvRLogLb ⟨{ γ with reg := r2 }, pre2, a2⟩ L2 m2 am2 hai2 hm2 h2 hs2 $$ H2
  iapply (tokCmtD_agree γ.cl _ am1.name am2.name)
  iframe T1 T2

end ghost

end EtcdGrove
end Perennial
