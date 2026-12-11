/-
**The lemmas of S9's close** (#90, the promise ghost, sessions pg101 on; `notes/lease-stage-b.md` pg90, pg96, pg97,
pg100): what `revokeExpiredLease` feeds `closeOkK_of_seal` from `Expired`'s seal. Defs tier (pure lemmas and
persistent-fact lemmas over the KV invariant and the lessor's pins); no spec, statement or invariant text.
- **The TTL agreement** (`kvLeases_ttl_agree`, pure): a lease's TTL in the fold's lease table is the same at two
  comparable prefixes, given the longer one's grant ids distinct (a lease leaves the table only by a revocation, and
  comes back only by a second grant of its id). Its use (`ttlRec_ttlK_agree`): a TTL record of the server's lessor
  (through the TTL pin `srvWlt`) and a `ttlK` of one lease agree, under an update at a mask holding `kvN` (the longer
  prefix's `Nodup`, `kvInv_grantIds_nodup`).
- **`hgr`'s grant arm** (`hgr_grantArm`, pg90's plan): `Expired`'s grant arm (the segment's first entry `x0`, a
  `.grant`, its `Wg` at the bound `τ0` of its reading, its deadline under S3 and its TTL record) bounds a grant promise
  by the seal: the stamp is `Wg`'s (`gs` agreement), the TTL `x0`'s (`ttlRec_ttlK_agree`), `promise_le_reach` at
  `x0`'s `entryOk` (`lease.xhistLb_entryOk`), then `renewTok_le_seal` at `renewTok_segFirst_grant`.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTimeGhost
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageLeasesOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GrantFresh

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- (#90 pg101, S9's close) **A lease's TTL is the same at two comparable prefixes**: the longer prefix's table holds
the lease at the shorter one's TTL, unless its id was granted between them (`kvRaftOfOn_table_mem`), which the longer
prefix's distinct grant ids exclude (the id, live at the shorter prefix, was granted in it: `kvLeases_grant_fresh`);
the table's ids are distinct (`kvRaftOfOn_table_nodup`). -/
theorem kvLeases_ttl_agree (γk : KVNames) {P Q : List EntryModel} (hpq : P <+: Q)
    (h0 : mvcc.LogNoLease γk.log0) (hrv : γk.lm = .revocable) (hnd : (logRevGrantIds γk.lm Q).Nodup)
    {id t1 t2 : w64} (h1 : (id, t1) ∈ kvLeases γk P) (h2 : (id, t2) ∈ kvLeases γk Q) : t1 = t2 := by
  obtain ⟨A, rfl⟩ := hpq
  have hQ : kvLeases γk (P ++ A) =
      (kvRaftOfOn γk.c0 γk.ch0 (kvFold γk P) (claimMaskFrom γk.c0 (kvClaim γk P) A)).2.2 := by
    unfold kvLeases kvFold kvClaim claimMask
    rw [claimMaskFrom_append, kvRaftOfOn_append]
  rw [hQ] at h2
  rcases kvRaftOfOn_table_mem _ _ _ _ _ h2 with h | h
  · have hn : (kvLeases γk P).ids.Nodup := by
      unfold kvLeases kvFold; exact kvRaftOfOn_table_nodup _ _ _ _ List.nodup_nil
    have he := table_eq_of_id hn h1 h rfl
    exact (Prod.mk.inj he).2
  · exfalso
    have hA : id ∈ logRevGrantIds γk.lm A := by
      obtain ⟨e, he, -, hg⟩ := (mem_srvGrantLog _ _).1 h
      rw [hrv]
      apply mem_logRevGrantIds_claimMask (c₀ := γk.c0) (c := kvClaim γk P)
      unfold logRevGrantIds; exact List.mem_filterMap.2 ⟨e, he, hg⟩
    have hP : id ∈ logRevGrantIds γk.lm P := by
      apply Classical.byContradiction
      intro hP
      exact kvLeases_grant_fresh γk P h0 hrv id hP
        (by unfold LeaseTable.ids; exact List.mem_map.2 ⟨(id, t1), h1, rfl⟩)
    unfold logRevGrantIds at hnd hA hP
    rw [List.filterMap_append] at hnd
    exact (List.nodup_append.1 hnd).2.2 id hP id hA rfl

end pure

theorem kvN_sub_promise : (↑kvN : CoPset) ⊆ (⊤ : CoPset) \ ↑promiseN := by
  intro x hx
  exact CoPset.in_diff.2 ⟨CoPset.subseteq_top x hx, fun hp =>
    ndot_ne_disjoint nroot (show "server_kv" ≠ "lease_promise" by decide) x ⟨hx, hp⟩⟩

theorem lessorTimeN_sub_promise : (↑lease.lessorTimeN : CoPset) ⊆ (⊤ : CoPset) \ ↑promiseN := by
  intro x hx
  exact CoPset.in_diff.2 ⟨CoPset.subseteq_top x hx, fun hp =>
    ndot_ne_disjoint nroot (show "lessor_time" ≠ "lease_promise" by decide) x ⟨hx, hp⟩⟩

section srv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- (#90 pg101, S9's close) **A TTL record of the server's lessor and a `ttlK` of one lease agree** (in a revocable
deployment): the record's TTL pin (`srvWlt`, after a step: the fact is pure, so the update strips it) and `ttlK` name
the lease at two comparable prefixes, whose longer one's grant ids are distinct (`kvInv_grantIds_nodup`), so the
two TTLs are one (`kvLeases_ttl_agree`). -/
theorem ttlRec_ttlK_agree (γ : ServerRaftNames) (γk : KVNames) (γl : GName) (id : w64) (T : Int) (t : w64)
    (E : CoPset) (hE : ↑kvN ⊆ E) (hrv : γk.lm = .revocable) (h0 : mvcc.LogNoLease γk.log0) :
    ⊢ kvInv (GF := GF) γ γk -∗ lease.lessorTtlPin γl (srvWlt γk) -∗ lease.ttlRec γl id T -∗ ttlK γk id t -∗
      |={E}=> ⌜T = sint.Z t⌝ := by
  iintro #Hinv #Hp #Hr #Ht
  ihave #HW := lease.ttlRec_pin γl (srvWlt γk) id T $$ [$Hp $Hr]
  ihave HX : iprop(▷ (∃ (P : List EntryModel) (tr : w64), monoListLbOwn γk.rlog P ∗
      ⌜(id, tr) ∈ kvLeases γk P ∧ T = sint.Z (lease.grantTTL γk.lt.mt tr)⌝)) $$ [HW]
  · inext
    ihave HW' := srvWlt_elim γk γl id T $$ HW
    iapply HW'
    ipureintro; exact hrv
  icases HX with >HX
  icases HX with ⟨%P, %tr, #HP, %hP⟩
  iunfold ttlK at Ht
  icases Ht with ⟨%P', %tr', #HP', %hP'⟩
  ihave %Hc := mono_list_lb_valid γk.rlog P P' $$ HP HP'
  rcases Hc with h | h
  · imod kvInv_grantIds_nodup γ γk P' E hE $$ Hinv HP' with %hnd
    imodintro
    ipureintro
    rw [hP.2, hP'.2, kvLeases_ttl_agree γk h h0 hrv hnd hP.1 hP'.1]
  · imod kvInv_grantIds_nodup γ γk P E hE $$ Hinv HP with %hnd
    imodintro
    ipureintro
    rw [hP.2, hP'.2, kvLeases_ttl_agree γk h h0 hrv hnd hP'.1 hP.1]

/-- (#90 pg101, S9's close; `closeOkK_of_seal`'s `hgr`, the grant arm, pg90's plan) **`Expired`'s grant arm bounds a
grant promise by the seal**: the segment's first entry `x0` is a `.grant` with `Wg` at `τ0'` (at most its reading's
real time) and, under S3, the deadline `x0.a.1 + x0.t·10⁹ ≤ x0.m`. A grant promise's stamp is `Wg`'s (`gs`
agreement), its TTL `x0`'s (`ttlRec_ttlK_agree`), so the promise is at most `x0`'s bound (`promise_le_reach`,
`entryOk`), which is at most the seal (`renewTok_le_seal`, `x0` a token of the sealed segment). -/
theorem hgr_grantArm (γ : ServerRaftNames) (γk : KVNames) (γl : GName) (id : w64) (ε : Nat) (h : List lease.XEntry)
    (xs x0 : lease.XEntry) (τ0' : Rat) (hrv : γk.lm = .revocable) (h0 : mvcc.LogNoLease γk.log0)
    (hS3 : lease.xS3) (hf : lease.segFirst h ε = some x0) (hk : x0.kind = .grant) (hτ : τ0' ≤ (x0.a.2 : Rat))
    (hdl : lease.xS3 → sint.Z x0.a.1 + x0.t * 1000000000 ≤ x0.m) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvWPins γk γl -∗ lease.lessorRdInv γl -∗ lease.xhistLb γl id h -∗
      lease.sealed γl id ε (lease.segIdx h ε) xs -∗ lease.lessorWg γl id ε τ0' -∗ lease.ttlRec γl id x0.t -∗
      □ ∀ τ0 : Rat, ∀ t : w64, id ↪[γk.lt.gs]□ τ0 -∗ ttlK γk id t -∗
        □ (∀ Pc : List EntryModel, monoListLbOwn γk.rlog Pc -∗
          ⌜Pc.length < 2 ^ 64 → lastIsClaim γk Pc ε → id ∉ (kvLeases γk Pc).ids⌝) -∗
        |={(⊤ : CoPset) \ ↑promiseN}=> ⌜promiseUntilK τ0 t ≤ xs.E⌝ := by
  have hwg : lease.lessorTimePins (GF := GF) γl (srvW γk) (srvWp γk) (srvWg γk) ∗ lease.lessorWg γl id ε τ0' ⊢
      ▷ □ srvWg γk γl id ε τ0' :=
    lease.lessorWvAt_pin γl (srvW γk) (srvWp γk) (srvWg γk) 2 [id] ε τ0'
  rw [srvWPins_revocable γk γl hrv]
  iintro #Hinv ⟨#Hp, #Htp, -⟩ #Hri #Hlb #Hsl #Hwg #Hrec
  imodintro
  iintro %τ0 %t #Hg #Ht -
  ihave #HW := hwg $$ [$Hp $Hwg]
  ihave HEq : iprop(▷ ⌜τ0' = τ0⌝) $$ [HW Hg]
  · inext
    iunfold srvWg at HW
    icases HW with ⟨-, -, #Hs⟩
    ihave %Hv := ghostMapElem_agree id γk.lt.gs DFrac.discard DFrac.discard _ _ $$ Hs Hg
    ipureintro; exact Hv
  icases HEq with >%HEq
  subst HEq
  imod ttlRec_ttlK_agree γ γk γl id x0.t t _ kvN_sub_promise hrv h0 $$ Hinv Htp Hrec Ht with %ht
  imod lease.xhistLb_entryOk γl id h x0 _ lessorTimeN_sub_promise (lease.segAt_mem (lease.segFirst_mem hf))
    $$ [$Hri $Hlb] with %hok
  ihave #Htok := lease.renewTok_segFirst_grant γl id h ε x0 hf hk $$ Hlb
  imod lease.renewTok_le_seal γl id ε (lease.segIdx h ε) xs x0 _ lessorTimeN_sub_promise $$ [$Hri $Hsl $Htok]
    with %hle
  imodintro
  ipureintro
  have hpr := lease.promise_le_reach (a := x0.a) (T := x0.t * 1000000000) hτ (hdl hS3)
  unfold lease.entryOk at hok
  unfold promiseUntilK
  rw [← ht]
  rw [hok] at hle
  exact Rat.le_trans hpr hle

end srv

end EtcdGrove
end Perennial
