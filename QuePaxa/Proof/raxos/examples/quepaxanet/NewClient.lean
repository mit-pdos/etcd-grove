/-
`newClient(d, c, false)` (`quepaxanet.go`), client machine `c`'s QuePaxa client (the lab's
`Kit/NewClient.lean`, re-based): it waits for the configuration (`awaitConf` on its configuration
address), makes its `Sys` with one `replica` per server of the deployment (`replica_init`) and
the lock invariant `sysInv` from its share `clientRes` (the registry counter's half at 0, its
tickets, `ticketsOf_perm`), listens at its address (retrying), starts `accept` and connects to
every replica (retrying). The library specs are parameters.
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.Op

@[expose] public section

variable [Perennial.raxos.QpCfg]

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace raxos.examples.quepaxanet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
open raxos raxos.pure raxos.msg

theorem name_w64 [GooseExts] (c : Nat) : W64 21 + W64 (c : Int) = W64 ((21 + c : Nat) : Int) := by
  word

theorem slice_idx (k L : Nat) (len : w64) (hL : L = sint.nat len) (h0 : 0 ≤ sint.Z len)
    (hk : k < L) (hb : L < 2 ^ 32) :
    0 ≤ sint.Z (W64 (k : Int)) ∧ sint.Z (W64 (k : Int)) < sint.Z len ∧
      (sint.Z (W64 (k : Int))).toNat = k := by
  refine ⟨by word, by word, by word⟩

theorem len_eq_w64 (L : Nat) (len : w64) (hL : L = sint.nat len) (h0 : 0 ≤ sint.Z len)
    (hb : L < 2 ^ 32) : len = W64 (L : Int) := by
  word

theorem not_lt_eq (k L : Nat) (len : w64) (hL : L = sint.nat len) (h0 : 0 ≤ sint.Z len)
    (hkL : k ≤ L) (hb : L < 2 ^ 32) (h : ¬ sint.Z (W64 (k : Int)) < sint.Z len) : k = L := by
  word

theorem lt_of_lt_len (k L : Nat) (len : w64) (hL : L = sint.nat len) (h0 : 0 ≤ sint.Z len)
    (hkL : k ≤ L) (hb : L < 2 ^ 32) (h : sint.Z (W64 (k : Int)) < sint.Z len) : k < L := by
  word

private theorem w64_succ (k : Nat) : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
  rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]
variable [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- Client `c`'s address carries the client port's protocols. -/
theorem clientProto_of_shared (γ : QNames) (c : Nat) (hc : c < nC) :
    sharedRes (GF := GF) γ ⊢ addrProto (clientAddr c) (clientInProto γ c) silentProto := by
  unfold sharedRes netProtos
  iintro ⟨-, -, ⟨#Hcs, -, -, -, -⟩, -⟩
  iapply (BigSepL.bigSepL_mem (Φ := fun c : Nat => addrProto (Gg := Gg) (clientAddr c)
    (clientInProto (GF := GF) γ c) silentProto) (List.mem_range.2 hc))
  iexact Hcs

end ghost

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem' : raxos.examples.quepaxanet.Assumptions]
variable [π : NetProtoGS]
variable [net.Assumptions] [go.BasicIntoValInj] [_root_.Perennial.bufio.Assumptions]
variable [_root_.Perennial.io.Assumptions] [time.Assumptions]
variable [raxos.proto.client.Assumptions] [raxos.replica.src.Assumptions] [ps : hyp.PbSpecs GF]
variable [QpBufioDeps GF]

attribute [local instance] HeapGS.goose_globalGS

local notation "kpkg" => pkg_id.raxos.examples.quepaxanet

set_option goose.wp.extras true

theorem newClient.wp_proof (wp_Listen : net.Listen.spec (GF := GF) (hG := hG))
    (wp_Accept : net.Listener.Accept.spec (GF := GF) (hG := hG))
    (wp_Read : net.Conn.Read.spec (GF := GF) (hG := hG))
    (wp_Write : net.Conn.Write.spec (GF := GF) (hG := hG))
    (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG))
    (wp_ReadFull : raxos.ioLt.ReadFull.spec (GF := GF) (hG := hG))
    (wp_Dial : net.Dial.spec (GF := GF) (hG := hG))
    (wp_NewReader : EtcdGrove.bufio.NewReader.specOk (GF := GF) (hG := hG))
    (γ : QNames) (v : raxos.examples.quepaxanet.Deployment) (c : Nat) (hc : c < nC) :
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ quepaxa_dist.deployRepr v QpCfg.cfgD ∗ clientRes γ c }}
      (App (App (App (Val (@! raxos.examples.quepaxanet.newClient)) (Val #v))
        (Val #(W64 (c : Int)))) (Val #false))
    {{ (s : Loc), RET #s; isSysL γ c s }} := by
  have hlt := nC_lt
  have hns := nS_le
  have hnC32 : nC < 2 ^ 32 := by omega
  have hnS32 : nS < 2 ^ 32 := by omega
  wp_start as ⟨#Hd, Hres⟩
  unfold clientRes
  icases Hres with ⟨Hcnt, Htix, #Hsh⟩
  ihave %Hlen := quepaxa_dist.deployRepr_lens v QpCfg.cfgD $$ Hd
  iunfold quepaxa_dist.deployRepr at Hd
  icases Hd with ⟨#Hsv, #Hcv⟩
  obtain ⟨me, hme, hmeC, hmeF, -⟩ := client_get hc
  wp_auto
  obtain ⟨hc0, hc1, hc2⟩ := slice_idx c nC _ Hlen.2.2.1 Hlen.2.2.2 hc hnC32
  simp only [hc0, hc1, _root_.and_self, ↓reduceIte]
  wp_apply (wp_load_slice_index v.Clients' (sint.Z (W64 (c : Int)))
    (QpCfg.cfgD.clients.map quepaxa_dist.ClientAddrs.val) DFrac.discard me.val hc0) $$ [] as -
  · iframe #; ipureintro
    rw [hc2, List.getElem?_map, hme]; rfl
  try wp_auto
  wp_apply (wp_make_bag1 (confP γ)) as %ch ⟨%γc, #Hch⟩
  try wp_auto
  have hnsv : v.Servers'.len = W64 (nS : Int) := len_eq_w64 nS _ Hlen.1 Hlen.2.1 hnS32
  ihave #Hpr := cconfProto_of_shared γ c hc $$ Hsh
  wp_apply wp_fork $$ []
  · rw [hnsv]
    rw [← hmeF]
    wp_apply awaitConf.wp_proofOf wp_Listen wp_Accept wp_Read wp_Write wp_Close wp_ReadFull γ _ ch γc
      $$ [$Hpkg $Hpr $Hch]
    itrivial
  wp_apply (wp_bag_receive γc ch (confP γ)) $$ [$Hch] as %cv' Hv
  unfold confP
  icases Hv with ⟨%cf, ⟨%Hv, %hcf⟩, -⟩
  subst Hv
  wp_apply registerProto.wp_proof
  wp_apply (wp_map_make1 (K := GoString) (V := Loc) go.string _) as %wm Hwm
  wp_apply (wp_map_make1 (K := GoString) (V := Bool) go.string _) as %am Ham
  irename «$r0» => Hsys
  icases typedPointsto_split _ _ _ $$ Hsys with Hsys
  try simp only [TypedPointsto.typedPointstoDef]
  icases Hsys with ⟨conf, cc, nc, name, checks, mu, waiting, answered, replicas, next, -⟩
  have hncv : v.Clients'.len = W64 (nC : Int) := len_eq_w64 nC _ Hlen.2.2.1 Hlen.2.2.2 hnC32
  rw [hncv, name_w64 c]
  ihave HI : (∃ (k : Nat) (mv : raxos.examples.quepaxanet.ServerAddrs) (rsl : GoSlice)
      (rls : List Loc), "i" ∷ i_ptr ↦ W64 (k : Int) ∗ "sv" ∷ sv_ptr ↦ mv ∗
      "replicas" ∷ structFieldRef raxos.examples.quepaxanet.Sys go!"replicas" «$r0_ptr» ↦ rsl ∗
      "Hrsl" ∷ rsl ↦* rls ∗ "Hcap" ∷ ownSliceCap Loc rsl (DFrac.own 1) ∗
      "Hreps" ∷ repsOk γ c rls ∗ "%Hk" ∷ ⌜rls.length = k ∧ k ≤ nS⌝ :
      IProp GF) $$ [i sv replicas]
  · iexists 0, _, slice.nil, []
    iframe i sv replicas
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    isplitl []
    · unfold repsOk; iapply BigSepL.bigSepL_nil.2; iempintro
    ipureintro; simp
  wp_for HI
  wp_if_destruct
  · have hk : k < nS := lt_of_lt_len k nS _ Hlen.1 Hlen.2.1 Hk.2 hnS32
      (by first | exact Hif | exact of_decide_eq_true (go.IntoValInj.intoVal_inj (V := Bool) Hif))
    obtain ⟨hk0, hk1, hk2⟩ := slice_idx k nS _ Hlen.1 Hlen.2.1 hk hnS32
    simp only [hk0, hk1, _root_.and_self, ↓reduceIte]
    have hk1 : 1 ≤ k + 1 ∧ k + 1 ≤ nS := ⟨Nat.succ_pos k, hk⟩
    obtain ⟨sm, hsm, hsmP, -, -⟩ := server_get (k := k + 1) hk1
    rw [Nat.add_sub_cancel] at hsm
    wp_apply (wp_load_slice_index v.Servers' (sint.Z (W64 (k : Int)))
      (QpCfg.cfgD.servers.map quepaxa_dist.ServerAddrs.val) DFrac.discard sm.val hk0) $$ [] as -
    · iframe #; ipureintro
      rw [hk2, List.getElem?_map, hsm]; rfl
    try wp_auto
    rw [← hsmP]
    imod replica_init γ c (k + 1) hc hk1 «$sl0_ptr» $$ «$sl0» Hsh with #Hrep
    wp_bind (App (Val (GoInstruction (CompositeLiteral _))) (Val (LiteralValueV _)))
    iapply wp_slice_literal (V := Loc) [«$sl0_ptr»]
    wp_auto
    isplitl []
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply (wp_slice_append (V := Loc) rsl rls _ [«$sl0_ptr»] (DFrac.own 1)) $$ [Hrsl Hcap Hsl]
      as %rsl' ⟨Hrsl, Hcap, -⟩
    · iframe Hrsl Hcap Hsl
    try wp_auto
    wp_for_post
    iframe
    iexists k + 1, _, rsl', rls ++ [«$sl0_ptr»]
    rw [w64_succ]
    iframe Hrsl Hcap i sv replicas
    isplitl [Hreps]
    · unfold repsOk
      iapply BigSepL.bigSepL_snoc.2
      iframe Hreps
      rw [Hk.1]
      iexact Hrep
    ipureintro
    simp only [List.length_append, List.length_singleton]
    exact ⟨by rw [Hk.1], hk⟩
  · have hlen : rls.length = nS := by
      rw [Hk.1]
      exact not_lt_eq k nS _ Hlen.1 Hlen.2.1 Hk.2 hnS32
        (by first | exact Hif | (intro h; apply Hif; rw [decide_eq_true h]))
    have hle : rls.length ≤ nS := Nat.le_of_eq hlen
    ipersist name
    ipersist cc
    ipersist nc
    ipersist checks
    ipersist replicas
    iapply fupd_wp
    imod ownSlice_persist _ _ _ $$ Hrsl with #Hrsl
    ihave Htix := (BigSepL.bigSepL_perm (ticketsOf_perm c)).1 $$ Htix
    imod sync.init_Mutex (sysInv γ c «$r0_ptr») ⊤ _ $$ mu [waiting Hwm next Hcnt Htix] with #Hmu
    · inext
      unfold sysInv ticketsFrom waitChans
      iexists wm, ∅, 0
      iframe waiting Hwm Htix
      isplitl []
      · iapply BigSepM.bigSepM_empty.2; iempintro
      isplitl [next]
      · iExactEq next; rfl
      isplitr
      · ipureintro; exact Nat.zero_le _
      unfold cntHalf; iexact Hcnt
    ihave #Hsys : isSysL γ c «$r0_ptr» $$ [Hreps]
    · unfold isSysL sysFields
      iexists rsl, rls
      iframe name cc nc checks replicas Hrsl Hmu Hsh
      isplitl []
      · ipureintro; exact ⟨hc, hle⟩
      iexact Hreps
    imodintro
    try wp_auto
    rw [← hmeC]
    ihave #Hcp := clientProto_of_shared γ c hc $$ Hsh
    ihave %Hok := addrTok_ok (clientAddr c) $$ [Hcp]
    · iapply addrProto_tok $$ Hcp
    have wp_L := net.Listen.spec_addrOk wp_Listen
    ihave #HnetPk : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
    · solve_pkg_init
    wp_apply wp_L go!"tcp" net.tcpNet_tcp (clientAddr c) as %li %err Hres
    · (try iframe HnetPk)
      isplitr
      · ipureintro; exact Hok
      iapply listen_au $$ Hcp
    ihave HLs : (∃ (lv' err' : GoInterface), "l" ∷ l_ptr ↦ lv' ∗ "err" ∷ err_ptr ↦ err' ∗
        "Hl" ∷ ((⌜err' = interface.nil⌝ ∗ ∃ l, net.isListener lv' l ∗
            netLis (extLocalGS netExt (L := hG.goose_localGS)) l (clientAddr c) true ∗
            netLisAt (extLocalGS netExt (L := hG.goose_localGS)) l (clientAddr c)) ∨
          ⌜err' ≠ interface.nil⌝) : IProp GF) $$ [l err Hres]
    · iexists li, err
      iframe l err
      icases Hres with (H | ⟨%x, -, #Herr⟩)
      · ileft; iexact H
      · iright
        ihave %Hne := net.resErr_netErr _ _ _ _ _ _ _ $$ Herr
        obtain ⟨pe, rfl⟩ := Hne.2 (by simp)
        ipureintro; simp
    wp_for HLs
    icases Hl with (⟨%He, %lv, #Hli, Hl, #Hla⟩ | %Hne)
    · subst He
      wp_auto
      rw [if_neg (by
          intro h
          have h' := of_decide_eq_true h
          exact absurd (go.IntoValInj.intoVal_inj (V := Bool) h') (by decide)),
        if_pos (by simp)]
      wp_auto
      wp_apply wp_fork $$ [Hl]
      · wp_apply Sys.accept.wp_proof wp_Accept wp_Read wp_Close wp_NewReader γ c «$r0_ptr» lv' lv $$ [Hl]
        · iframe Hsys Hcp Hli Hl Hla
        itrivial
      ihave %Hrl := ownSlice_len _ _ _ $$ Hrsl
      ihave HI2 : (∃ j : w64, "i" ∷ i_ptr ↦ j ∗ "r" ∷ (∃ rl : Loc, r_ptr ↦ rl) ∗
          "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z rsl.len⌝ : IProp GF) $$ [i r]
      · iexists W64 0
        iframe i
        isplitl [r]
        · iexists _; iexact r
        ipureintro; constructor <;> word
      wp_for HI2
      wp_if_destruct
      · have Hif' : sint.Z j < sint.Z rsl.len := by
          first | exact Hif | (have h := go.IntoValInj.intoVal_inj (V := Bool) Hif; simpa using h)
        have hidx : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z rsl.len := ⟨Hj.1, Hif'⟩
        simp only [hidx, _root_.and_self, ↓reduceIte]
        list_elem rls (sint.Z j).toNat as rl
        wp_apply wp_load_slice_index rsl (sint.Z j) rls DFrac.discard rl hidx.1 $$ [Hrsl] as -
        · iframe Hrsl; ipureintro; exact Hrl_lookup
        iunfold repsOk at Hreps
        icases (BigSepL.bigSepL_lookup_acc (Φ := fun i rl => iprop(isReplica γ c (i + 1) rl))
          Hrl_lookup).1 $$ Hreps with ⟨#Hrep, Hback⟩
        ihave Hreps := Hback $$ Hrep
        have hset : rls.set (sint.Z j).toNat rl = rls := by
          obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.1 Hrl_lookup
          rw [← he, List.set_getElem_self]
        rw [hset]
        icases r with ⟨%rl0, r⟩
        wp_auto
        ihave HI3 : ("Hrep" ∷ isReplica γ c ((sint.Z j).toNat + 1) rl : IProp GF) $$ []
        · iexact Hrep
        wp_for HI3
        wp_apply replica.tryConnect.wp_proof wp_Dial wp_Write wp_Close γ c _ rl $$ [Hrep] as %ok -
        · iframe Hrep
        cases ok
        · rw [if_pos (by simp)]
          wp_auto
          wp_apply time.wp_Sleep
          wp_for_post
          iframe
          iexact Hrep
        · rw [if_neg (by
            intro h
            have h' := of_decide_eq_true h
            exact absurd (go.IntoValInj.intoVal_inj (V := Bool) h') (by decide)), if_pos (by simp)]
          wp_for_post
          iframe
          isplitl [Hreps]
          · unfold repsOk; iexact Hreps
          iexists j + W64 1
          iframe
          isplitl [r]
          · iexists _; iexact r
          ipureintro; word
      · have Hif' : ¬ sint.Z j < sint.Z rsl.len := by
          intro h; apply Hif; first | exact h | simp [h]
        (try rw [if_pos (by simp [Hif'])])
        (try wp_auto)
        iapply HΦ; iexact Hsys
    · rcases err' with ie | _
      · simp only
        wp_auto
        rw [ite_eq_left_of_eq_true _ _ (by simp)]
        wp_auto
        wp_apply time.wp_Sleep
        try wp_auto
        rw [← hmeC]
        ihave #HnetPk : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
        · solve_pkg_init
        wp_apply wp_L go!"tcp" net.tcpNet_tcp (clientAddr c) as %li2 %err2 Hres2
        · (try iframe HnetPk)
          isplitr
          · ipureintro; exact Hok
          iapply listen_au $$ Hcp
        wp_for_post
        iframe
        iexists li2, err2
        iframe
        icases Hres2 with (H | ⟨%x, -, #Herr⟩)
        · ileft; iexact H
        · iright
          ihave %Hne := net.resErr_netErr _ _ _ _ _ _ _ $$ Herr
          obtain ⟨pe, rfl⟩ := Hne.2 (by simp)
          ipureintro; simp
      · exact absurd rfl Hne

end proof

end raxos.examples.quepaxanet
end Perennial
