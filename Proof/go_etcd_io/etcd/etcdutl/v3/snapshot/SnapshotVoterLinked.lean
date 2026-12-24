/- A committed image of a one-voter server contains precisely the member
that offline restore can trim. Use the batch's own applied-prefix lower
bound to exclude the first-start window, even on a restarted server. -/
module
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.SingleVoterLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CommitSaveL
import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterImageRest
import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestLeased

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open backend Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.api

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The log prefix and its view suffice. Both the live lock and the
pre-commit hook preserve this evidence. -/
theorem single_of_prefix (d : mvcc.KBReal) (D : Data) (id : w64)
    (γr : ReadNames) (k0 : Nat) (A : List EntryModel)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (Himg : restImg γr k0 A (rbData d.P D)) (Hlen : 1 ≤ A.length)
    (Em : CoPset) (hL : ↑srvLogN ⊆ Em) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft A ⊢
      |={Em}=> ⌜(∃ i v, bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr i, v)]) ∧
          bktEnts (bktOf D mvcc.membersRemovedBI.name) = []⌝ := by
  iintro ⟨#Hinv, #HA⟩
  ihave #Hinv' := Hinv
  iunfold srvRaftLogInv at Hinv'
  icases Hinv' with ⟨-, #Hcl, -, -, %Hpre, #Hb, %Hvs⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, %Hurl, -, -, %Hbcc⟩
  ihave %Hpfx := srvRLogLb_prefix γr.raft _ A $$ [Hb HA]
  · iframe Hb HA
  ihave %Hidx := srvRLogLb_idx γr.raft A $$ HA
  ihave #HA' := HA
  iunfold srvRLogLb at HA'
  icases HA' with ⟨#Hcomm, -⟩
  imod srv_committed_ccBoot γr.raft _ Em hL $$ [$Hinv $Hcomm] with %Hcc
  imodintro
  ipureintro
  have hps := Hvs.2.2.1
  have hnd := Hvs.2.1
  have hbcc : ∀ e ∈ γr.raft.raft.boot, ∀ cc, ccDecodeV1 e.Data' = some cc →
      ccAddOk (GMap.listToSet γr.raft.raft.vs) cc := fun e he cc hd => Hbcc e he cc hd
  obtain ⟨R, hR⟩ : γr.raft.raft.boot.map EntryModel.ofM <+: A := by
    rcases Hpfx with h | h
    · exact h
    · have hl := h.length_le
      rw [List.length_map, hps.1, hv, List.length_singleton] at hl
      rw [h.eq_of_length (by rw [List.length_map, hps.1, hv, List.length_singleton]; omega)]
      exact List.prefix_refl _
  have hcc : ∀ e ∈ R, e.typ ≠ W32 0 → ∀ cc, ccDecodeV1 e.data = some cc →
      ccApplyOk (GMap.listToSet γr.raft.raft.vs) cc := by
    intro e he hne cc hd
    have hin : e ∈ A := by rw [← hR]; exact List.mem_append_right _ he
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hin
    obtain ⟨-, hty⟩ := Hidx k e (by rw [← hke]; exact List.getElem?_eq_getElem hk)
    have h1 := (hty.resolve_left hne).1
    exact Hcc e.toLE (by simp only [srvLE, Hpre, List.nil_append]; exact List.mem_map_of_mem hin) h1 cc hd
  have hm := fold_memVoters _ (W64 0) R _ (memVoters_boot _ _ hps hnd Hurl hbcc) hcc
  let r := restModel (W64 0) γr.raft.raft.boot A
  have hr : memVoters [id] [id] r := by
    rw [hv] at hm
    simpa only [r, restModel, ← hR, List.foldl_append, List.foldl_map] using hm
  rcases Himg with ⟨⟨f, _, Hbk⟩, _⟩ | ⟨rfl, _⟩
  · rw [Hpre, List.nil_append, hc, ← hR, restModelAt_catch _ _ k0 R hps hnd Hurl hbcc, hR] at Hbk
    have he : ∀ n ∈ [go!"members", go!"members_removed"], (rbData d.P D).lookup n = r.bk.lookup n := by
      intro n hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl <;>
        rw [Hbk _ (by decide) (by unfold auth.authBkts; decide), restLeasesWith_lookup_other _ _ _ _ (by decide)] <;> rfl
    apply single_of_voters d D id {r with bk := rbData d.P D} rfl
    obtain ⟨h1, h2, h3, h4, h5⟩ := hr
    refine ⟨h1, ?_, ?_, ?_, ?_⟩ <;>
      simp only [memBktOf, he go!"members" (by simp), he go!"members_removed" (by simp)] <;> assumption
  · simp at Hlen

/-- A lower bound of one is enough because the boot log contains one
entry per voter. The physical reader's database and the lock's rest
image must refer to the same commit. The lock gets its resource back. -/
theorem single_of_srvPr (d : mvcc.KBReal) (D : Data) (id : w64)
    (γr : ReadNames) (k0 : Nat) (γls : GName)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (Em : CoPset) (hL : ↑srvLogN ⊆ Em) :
    srvRaftLogInv (GF := GF) γr.raft ∗ monoNatLbOwn γls 1 ∗ srvPr γr k0 γls (rbData d.P D) ⊢
      |={Em}=> srvPr γr k0 γls (rbData d.P D) ∗
        ⌜(∃ i v, bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr i, v)]) ∧
          bktEnts (bktOf D mvcc.membersRemovedBI.name) = []⌝ := by
  iintro ⟨#Hinv, #Hlb, Hpr⟩
  iunfold srvPr at Hpr
  icases Hpr with ⟨%A, #HA, Hn, %Himg⟩
  ihave %Hlen := monoNatLbOwn_valid γls _ A.length 1 $$ Hn Hlb
  imod single_of_prefix d D id γr k0 A hc hv Himg Hlen.2 Em hL $$ [$Hinv $HA] with %hs
  imodintro
  iframe %hs
  iunfold srvPr
  iexists A
  iframe HA Hn
  ipureintro; exact Himg

/-- The hook's persistent certificate works for either a replayed image
or a live apply. An index of zero gives no membership guarantee. -/
theorem single_of_ilCert (d : mvcc.KBReal) (D : Data) (id : w64)
    (γr : ReadNames) (k0 n0 : Nat) (m : w64)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (hm : 0 < uint.nat m) (Em : CoPset) (hL : ↑srvLogN ⊆ Em) :
    srvRaftLogInv (GF := GF) γr.raft ∗ ilCert γr k0 n0 (rbData d.P D) m ⊢
      |={Em}=> ⌜(∃ i v, bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr i, v)]) ∧
          bktEnts (bktOf D mvcc.membersRemovedBI.name) = []⌝ := by
  iintro ⟨#Hinv, #Hcert⟩
  iunfold ilCert at Hcert
  icases Hcert with (⟨%A, #HA, %h⟩ | ⟨%A, #HA, %h⟩)
  · ihave #Hi := Hinv
    iunfold srvRaftLogInv at Hi
    icases Hi with ⟨-, -, -, %h0, %hp, -, -⟩
    rw [hp, List.length_nil] at h0
    have he : (uint.nat m : Int) = uint.Z m := by simp [uint.nat]
    have hl := h.1
    iapply single_of_prefix d D id γr k0 A hc hv h.2 (by omega) Em hL $$ [$Hinv $HA]
  · iapply single_of_prefix d D id γr k0 A hc hv h.2.2 (by omega) Em hL $$ [$Hinv $HA]

end Perennial.EtcdGrove.restore
