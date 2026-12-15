/-
(Ported from dsverify-lab `examples/rabia/proof/Proof/rabia/examples/rabianet/{Op,NewClient}.lean`,
run `rabia-r1wake-1`, onto our driver's Go and `Net/`.)

The driver's client machine (`rabianet.go`), over the well-formed deployment (`RbCfg`):
`mkClient(d, conf, c)` (claim and configure `Conf` with the servers' network addresses `netAddrs(d)`
and the deployment's number of clients, `ClientTcpInit` and `Connect` to the proxy of server
`c mod n`, `d.Servers[c % n].Proxy`, the mutex over the endpoint state), `runClient(d, c)` (wait for
the configuration at `d.Clients[c].Conf`, `mkClient`, then `remote.ServeClient` at
`d.Clients[c].Serve` with `Op`) and `Client(d, c)` (`WellFormed(d)` and the index check, both passed,
then `runClient`). `Op` is a hypothesis here (`Op.spec`).
-/
module

public import Rabia.Spec.rabia.examples.rabianet.Client
public import Rabia.Spec.rabia.examples.rabianet.WellFormed
public import Perennial.Proof.sync.Link
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.rabia.examples.rabianet

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode model Net rabia.internal.message
  rabia.internal.config rabia.internal.tcp rabia

/-- Server `k`'s entry of the deployment, as a Go value (`ServerProof`'s, which this file does not
import: a proof imports no proof). -/
theorem cl_server_val_get [GooseExts] [RbCfg] {k : Nat} (hk : k < maxS) :
    (RbCfg.cfgD.servers.map rabia_dist.ServerAddrs.val)[k]? =
      some ⟨proxyAddr k, netAddr k, cfgAddr k⟩ := by
  have hk' : k < RbCfg.cfgD.servers.length := hk
  simp [proxyAddr, netAddr, cfgAddr, rabia_dist.Deployment.proxyAddrs,
    rabia_dist.Deployment.netAddrs, rabia_dist.Deployment.cfgAddrs,
    List.getElem?_eq_getElem hk', rabia_dist.ServerAddrs.val]

/-- Client `c`'s entry of the deployment, as a Go value: its serve and configuration addresses. -/
theorem client_val_get [GooseExts] [RbCfg] {c : Nat} (hc : c < nC) :
    (RbCfg.cfgD.clients.map rabia_dist.ClientAddrs.val)[c]? = some ⟨cliAddr c, cliCfgAddr c⟩ := by
  have hc' : c < RbCfg.cfgD.clients.length := hc
  simp [cliAddr, cliCfgAddr, rabia_dist.Deployment.serveAddrs, rabia_dist.Deployment.cliCfgAddrs,
    List.getElem?_eq_getElem hc', rabia_dist.ClientAddrs.val]

section pure
variable [RbCfg]

theorem outOk_outB (o : KvOutput GoString) (h : outOk o) : outB o := by
  cases o with
  | done => trivial
  | got w =>
    cases w with
    | none => trivial
    | some v => exact h

theorem clampO_val (o : KvOutput GoString) (h : outOk o) : (clampO o).1 = o := by
  simp [clampO_of o (outOk_outB o h)]

theorem kvOutV_outVal [GooseExts] (o : KvOutput GoString) : kvOutV o = outVal o := by
  rcases o with _ | _ | v <;> rfl

theorem kvInV_inVal [GooseExts] (i : KvInput GoString GoString) : kvInV i = inVal i := by
  cases i <;> rfl

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] [π : NetProtoGS]
variable [package_sem : rabia.examples.rabianet.Assumptions]
variable [math.rand.Hyps GF]
variable [_root_.Perennial.io.Assumptions] [net.Assumptions] [go.BasicIntoValInj]
variable [sync.Assumptions] [_root_.Perennial.bufio.Assumptions]
variable [tcp_sem : rabia.internal.tcp.Assumptions] [msg_sem : rabia.internal.message.Assumptions]
variable [RbCfg]

variable [ρ : _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS]

set_option goose.wp.extras true

theorem command.wp_proof (i : KvInput GoString GoString) :
    {{ (True : IProp GF) }}
      (App (Val (@! rabia.examples.rabianet.command)) (Val #(kvInV i)))
    {{ RET #(cmdOf i); True }} := by
  wp_start
  wp_auto
  cases i with
  | put k v =>
    simp only [kvInV]
    wp_auto
    rw [show ([48#8] ++ k ++ v : GoString) = cmdOf (.put k v) by simp [cmdOf, putCmd]]
    iapply HΦ; itrivial
  | get k =>
    simp only [kvInV]
    wp_auto
    rw [show ([49#8] ++ k : GoString) = cmdOf (.get k) by simp [cmdOf, getCmd]]
    iapply HΦ; itrivial

/-- `op1(x, c, in)`, `Op`'s body, with the endpoint state `clientAt` (held under `x.mu`). -/
theorem op1.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (γ : Names) (c : Nat) (hc : c < nC) (hbud : ρ.bud (cliAddr c) = some 24)
    (l t : Loc) (e : ClNames) (cf : RCfg)
    (i : KvInput GoString GoString) (hi : inputOk i) (Q : OpQ GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet ∗
        structFieldRef Sys go!"t" l ↦□ t ∗ clientChans γ c e t ∗ shared γ ∗ cfgIs γ.rab cf ∗
        clientAt γ c l e ∗ opAU γ.rab i Q ∗ _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.remote.budUnit (Gg := hG.goose_globalGS) (cliAddr c) }}
      (App (App (App (Val (@! rabia.examples.rabianet.op1)) (Val #l)) (Val #(W64 c)))
        (Val #(kvInV i)))
    {{ (o : Out), RET #o; clientAt γ c l e ∗ (⌜o = unkOutV⌝ ∨
        ∃ σ σ' out, ⌜o = kvOutV out ∧ (kv GoString GoString).step σ i σ' out ∧ outOk out⌝ ∗
          Q σ σ' out) }} := by
  wp_start as ⟨#Ht, #Hch, #Hsh, #Hcfg, Hat, HAU, Hu⟩
  have hc32 := lt_w32_of_lt_nC hc
  have hob := opBudget_ge
  have hcw : uint.nat (W64 (c : Int)) = c := by word
  iunfold clientAt at Hat
  icases Hat with ⟨%n, %sent, %K, %hat, Hnext, Hprod, HK, Hused⟩
  obtain ⟨hsent, hnb, hK⟩ := hat
  wp_auto
  wp_if_destruct
  · -- past the budget: unknown, nothing sent
    iapply HΦ
    isplitl [Hnext Hprod HK Hused]
    · iunfold clientAt
      iexists n, sent, K
      iframe
      ipureintro; exact ⟨hsent, hnb, hK⟩
    ileft; ipureintro; rfl
  -- the call's unit: at most 24 calls served, so `n + 1 ≤ 24 ≤ opBudget`
  ihave ⟨Hused, %hN⟩ := _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.remote.budUsed_add (Gg := hG.goose_globalGS) (cliAddr c) n $$ Hused Hu
  have hn24 : n + 1 ≤ 24 := hN 24 hbud
  have hn : n < opBudget := by omega
  try wp_auto
  unfold clientChans
  icases Hch with ⟨%sc, %rc, #Hsc, #Hrc, #Hspsc, #Hbag⟩
  have hfree : FKey.reg (c, n) ∉ K := fun h => Nat.lt_irrefl _ (hK n h)
  ihave #Hrab : isRabia γ.rab $$ [Hsh]
  · unfold shared; icases Hsh with ⟨#H, -⟩; iexact H
  iapply fupd_wp
  imod register γ.rab ⊤ (by simp) cf c n K hfree i hi Q $$ [Hrab Hcfg HK HAU]
    with ⟨HK, #Hreg, ⟨%γq, #Hq, #HsQ⟩, Hcol⟩
  · iframe Hrab Hcfg HK HAU
  imodintro
  wp_auto
  wp_apply (command.wp_proof i)
  wp_apply wp_slice_literal (V := GoString) (t := go.string) _
  isplitr
  · ipureintro; rfl
  iintro %cs ⟨Hcs, Hcap⟩
  wp_auto
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Hcs with #Hcs
  imodintro
  have hn32 : (W32 (n : Int)).toNat = n := by
    have : n < 2 ^ 32 := by omega
    simp only [BitVec.toNat_ofInt]; omega
  wp_apply (wp_spsc_send (t := Command.ty) e.send sc (clSendP γ c)
    (fun _ => iprop(False)) sent _) $$ [$Hspsc $Hprod] as Hprod
  · unfold clSendP
    iexists (CmdV.mk (W32 (uint.Z (W64 (c : Int)))) (W32 (n : Int)) 0 [cmdOf i])
    isplitr
    · ipureintro
      simp only [hn32, hsent]
      exact ⟨by simp, by omega, by omega⟩
    isplitr
    · unfold cmdRep
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl⟩
      iexact Hcs
    · unfold reqOk
      iexists cmdOf i
      isplitr
      · ipureintro
        refine ⟨?_, rfl, rfl, i, rfl, hi⟩
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
        word
      simp only [hn32]
      iexact Hreg
  -- the endpoint's state at `n + 1`, for `x.mu`'s invariant
  ihave Hat : clientAt γ c l e $$ [Hnext Hprod HK Hused]
  · unfold clientAt
    iexists n + 1, _, _
    rw [show W32 (n : Int) + W32 1 = W32 ((n + 1 : Nat) : Int) by word]
    iframe Hnext Hprod HK Hused
    ipureintro
    refine ⟨by simp [hsent], by omega, ?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with h | h
    · injection h with h; injection h with _ h; omega
    · have := hK m h; omega
  ihave #Htime : (isPkgInit (PROP := IProp GF) pkg_id.time) $$ []
  · iPkgInit
  wp_apply time.After.spec_pkgInit time.wp_After _ $$ [$Htime] as %tch %γt #Htch
  iclear Hcap
  irename «in» => Hin
  wp_for_core
  wp_auto
  cleanup_bool_decide
  wp_auto_lc 2
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists Command, inferInstance, inferInstance, inferInstance, inferInstance, rc, e.recv
    isplit
    · ipureintro; rfl
    isplit
    · iapply is_bag_is_chan $$ Hbag
    iapply bag_recv_au _ _ _ _ $$ [$Hlc1 $Hlc2] Hbag
    inext
    iintro %v Hv
    unfold repP cmdRep repOk
    icases Hv with ⟨%q, ⟨%hq, #Hcmds⟩, ⟨%s, %id, %rs, %bc, %j, %res, %cmds, %cmd, %hrep, #Hdec,
      #Hpobj, #Hrf, Hpf⟩⟩
    obtain ⟨hq1, hq2, hq3⟩ := hq
    obtain ⟨hr1, hr2, hrj, hbj, hr3⟩ := hrep
    wp_auto_lc 2
    wp_if_destruct
    rotate_left
    · -- another operation's reply: wait on
      wp_for_post
      iframe
    -- the reply to this operation
    have hseq : q.cliSeq.toNat = n := by
      rw [← hq2, Hif]
      have : n < 2 ^ 32 := by omega
      simp only [BitVec.toNat_ofInt]; omega
    ihave %Hclen := ownSlice_len _ _ _ $$ Hcmds
    rw [hr2] at Hclen
    have hl : v.Commands'.len = W64 1 := by
      obtain ⟨h1, h2⟩ := Hclen
      simp only [List.length_singleton] at h1
      word
    simp only [hl, decide_true, Bool.not_true]
    wp_auto
    rw [ite_eq_left (by rw [hl]; decide)]
    wp_apply wp_load_slice_index v.Commands' (sint.Z (W64 0)) q.commands _ res (by decide)
      $$ [$Hcmds] as -
    · ipureintro; rw [hr2]; rfl
    -- the registered command, and `Q` collected
    ihave #Hrf' := Hrf
    iunfold regFacts at Hrf'
    icases Hrf' with ⟨%hlenrb, #Hall⟩
    ihave ⟨%cm, %hcm, #Hreg'⟩ := (BigSepL.bigSepL_lookup hrj) $$ Hall
    rw [hbj] at hcm
    cases hcm
    ihave #Hreg2 : fact γ.rab (.reg (c, q.cliSeq.toNat)) (.cmd (cmdOf i)) $$ [Hreg]
    · rw [hseq]; iexact Hreg
    ihave %hcmd := fact_agree γ.rab (.reg (c, q.cliSeq.toNat)) (.cmd (cmdOf i))
      (.cmd cmd) $$ [Hreg2 Hreg']
    · iframe Hreg2 Hreg'
    injection hcmd with hcmd
    subst hcmd
    have hrj' : rs[j]? = some (c, n) := by rw [← hseq]; exact hrj
    iapply fupd_wp
    imod prefix_inputOk γ.rab ⊤ (by simp) s cmds $$ [Hrab Hpf] with ⟨%hok, Hpf⟩
    · iframe Hrab Hpf
    imod regFacts_inputOk γ.rab ⊤ (by simp) rs bc $$ [Hrab Hrf] with %hokb
    · iframe Hrab Hrf
    imod collect γ.rab ⊤ (by simp) (c, n) s i hi Q γq id rs bc j hrj' cmds
      $$ [Hrab Hlc1 Hcol Hq HsQ Hreg Hdec Hpobj Hrf Hpf] with HQ
    · iframe Hrab Hlc1 Hcol Hq HsQ Hreg Hdec Hpobj Hrf Hpf
    imod lc_fupd_elim_later $$ Hlc2 HQ with ⟨%σ', %o, %hstep, HQ⟩
    imodintro
    have hokL : ∀ x ∈ cmds ++ bc.take j, ∃ i, x = cmdOf i ∧ inputOk i := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hok x hx
      · exact hokb x (List.mem_of_mem_take hx)
    generalize cmds ++ bc.take j = L at hokL hstep hr3 ⊢
    have hne := noEmpty_stateOfCmds L hokL
    cases i with
    | put k v =>
      obtain ⟨hs1, rfl⟩ := hstep
      simp only [kvInV]
      wp_auto
      wp_for_post
      iapply HΦ
      isplitl [Hat]
      · iexact Hat
      iright
      iexists stateOfCmds L, σ', KvOutput.done
      iframe HQ
      ipureintro; exact ⟨rfl, ⟨hs1, rfl⟩, trivial⟩
    | get k =>
      obtain ⟨hs1, rfl⟩ := hstep
      have hk : k.length = 8 := hi
      have hres : res = [49#8] ++ k ++ (stateOfCmds L k).getD [] := by
        rw [hr3]
        simp [execCmd, cmdOf, getCmd, keyLen, List.take_of_length_le (show k.length ≤ 8 by omega)]
      subst hres
      simp only [kvInV]
      wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %hlen8
      have hL : ([49#8] ++ k ++ (stateOfCmds L k).getD []).length =
          9 + ((stateOfCmds L k).getD []).length := by simp [hk]; omega
      rw [hL] at hlen8 ⊢
      rw [decide_eq_false (by word)]
      wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_
      rw [hL]
      generalize hw : (stateOfCmds L k).getD [] = w at hlen8 ⊢
      have h9 : sint.nat (W64 1 + W64 8) = 9 := by decide
      have hm : sint.nat (W64 ((9 + w.length : Nat) : Int)) = 9 + w.length := by word
      rw [ite_eq_left (by word)]
      have hv : List.take (sint.nat (W64 ((9 + w.length : Nat) : Int)) - sint.nat (W64 1 + W64 8))
          (List.drop (sint.nat (W64 1 + W64 8)) ([49#8] ++ k ++ w)) = w := by
        rw [h9, hm]
        have : List.drop 9 ([49#8] ++ k ++ w) = w := by
          rw [show ([49#8] ++ k ++ w) = ([49#8] ++ k) ++ w by simp]
          exact List.drop_left' (by simp [hk])
        rw [this]; simp
      rw [hv]
      wp_auto
      wp_for_post
      iapply HΦ
      isplitl [Hat]
      · iexact Hat
      iright
      iexists stateOfCmds L, σ', KvOutput.got (stateOfCmds L k)
      iframe HQ
      ipureintro
      have hne' := hne k
      refine ⟨?_, ⟨hs1, rfl⟩, ?_⟩
      · cases hs : stateOfCmds L k with
        | none => rw [hs] at hw; subst hw; rfl
        | some x =>
          rw [hs] at hw hne'; simp only [Option.getD_some] at hw; subst hw
          have : x ≠ [] := fun h => hne' (by rw [h])
          simp [kvOutV, this]
      · cases hs : stateOfCmds L k with
        | none => trivial
        | some x =>
          rw [hs] at hw hne'; simp only [Option.getD_some] at hw; subst hw
          exact ⟨fun h => hne' (by rw [h]), by omega⟩
    done
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists time.Time, inferInstance, inferInstance, inferInstance, inferInstance, tch, γt
    isplit
    · ipureintro; rfl
    isplit
    · iapply is_bag_is_chan $$ Htch
    iapply bag_recv_au _ _ _ _ $$ [$Hlc1 $Hlc2] Htch
    inext
    iintro %v _
    wp_auto
    wp_for_post
    iapply HΦ
    isplitl [Hat]
    · iexact Hat
    ileft
    ipureintro; rfl
  · iapply BigAndL.bigAndL_nil.2
    itrivial

/-- `Op(x, c, in)` (`Op.spec`): `x.mu.Lock()`, `op1`, `x.mu.Unlock()`. -/
theorem Op.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : Op.spec (GF := GF) := by
  intro γ c l i Q hc hi
  wp_start as ⟨#Hsys, HAU, Hu⟩
  unfold is_sys
  icases Hsys with ⟨%hbud, %t, %mu, %e, %cf, #Ht, #Hmu, #Hch, #Hsh, #Hcfg, #Hconf, #Hlock⟩
  ihave #Hsync : (isPkgInit (PROP := IProp GF) pkg_id.sync) $$ []
  · iPkgInit
  wp_auto
  icases Hlock with ⟨%γHlock, #Hlock⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hsync $Hlock] as ⟨Hlocked, Hat⟩
  wp_apply op1.wp_proof γ c hc hbud l t e cf i hi Q $$ [$Hpkg $Ht $Hch $Hsh $Hcfg $Hat $HAU $Hu]
    as %o ⟨Hat, Hres⟩
  try wp_auto
  wp_apply sync.Mutex.wp_Unlock _ mu (clientAt γ c l e) $$ [$Hsync $Hlocked $Hat]
  · iexact Hlock
  try wp_auto
  iapply HΦ
  icases Hres with (%h | ⟨%σ, %σ', %out, %hp, HQ⟩)
  · ileft; ipureintro; exact h
  · iright; iexists σ, σ', out; iframe HQ; ipureintro; exact hp

/-- `mkClient(d, conf, c)` (`mkClient.spec`). -/
theorem mkClient.wp_proof (wp_netAddrs : netAddrs.spec (GF := GF))
    (wp_configure : configure.spec (GF := GF))
    (wp_ClientTcpInit : ClientTcpInit.spec (GF := GF))
    (wp_ClientTCP_Connect : ClientTCP.Connect.spec (GF := GF)) :
    mkClient.spec (GF := GF) := by
  intro γ v cf c σ hc hbud
  wp_start as ⟨#Hrepr, #Hcfg, Hcore, Hσ⟩
  ihave %Hok := cfgIs_ok' γ.rab cf $$ Hcfg
  have hS := maxS_le
  have hn : cf.n = maxS := Hok.n_eq
  have hn1 : 1 ≤ cf.n := by have := maxS_pos; omega
  have hc32 := lt_w32_of_lt_nC hc
  ihave %Hlens := rabia_dist.deployRepr_lens v RbCfg.cfgD $$ Hrepr
  obtain ⟨hls, hls0, hlc, hlc0⟩ := Hlens
  unfold cliCore
  icases Hcore with ⟨#Hsh, HK, Hest, -⟩
  wp_auto
  -- `configure(netAddrs(d), conf, uint64(len(d.Clients)))`
  wp_apply wp_netAddrs v RbCfg.cfgD $$ [Hrepr] as %ps Hps
  · iexact Hrepr
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod conf_claim σ ⊤ (by simp) $$ [$Hpkg $Hσ] with HC
  imodintro
  have hnc : v.Clients'.len = W64 (nC : Int) := by
    have h1 : nC = (sint.Z v.Clients'.len).toNat := hlc
    have hz : sint.Z v.Clients'.len = (nC : Int) := by omega
    have h2 : nC ≤ 2 ^ 27 := nC_le27
    word
  rw [hnc]
  ihave #Hps' : ps ↦*□ peerStrs cf $$ [Hps]
  · rw [peerStrs_eq cf Hok]; iexact Hps
  iclear Hps
  wp_apply wp_configure _ cf $$ [$Hpkg $HC $Hps'] as #Hconf
  · ipureintro; exact Hok
  -- `ClientTcpInit(uint32(c), d.Servers[c % conf.N].Proxy)`
  have hm : c % cf.n < cf.n := Nat.mod_lt _ (by omega)
  have hmS : c % cf.n < maxS := by omega
  have hmod : sint.Z (W64 (c : Int) % W64 (cf.n : Int)) = ((c % cf.n : Nat) : Int) := by
    have e1 : (W64 (c : Int)).toNat = c := by simp; omega
    have e2 : (W64 (cf.n : Int)).toNat = cf.n := by simp; omega
    have e3 : (W64 (c : Int) % W64 (cf.n : Int)).toNat = c % cf.n := by
      rw [BitVec.toNat_umod, e1, e2]
    word
  ihave #Hrepr' := Hrepr
  iunfold rabia_dist.deployRepr at Hrepr'
  icases Hrepr' with ⟨#Hss, -⟩
  have hk0 : 0 ≤ sint.Z (W64 (c : Int) % W64 (cf.n : Int)) := by rw [hmod]; omega
  have hkl : sint.Z (W64 (c : Int) % W64 (cf.n : Int)) < sint.Z v.Servers'.len := by
    have h1 : maxS = (sint.Z v.Servers'.len).toNat := hls
    rw [hmod]; omega
  have hlk : (RbCfg.cfgD.servers.map rabia_dist.ServerAddrs.val)[
      (sint.Z (W64 (c : Int) % W64 (cf.n : Int))).toNat]? =
      some ⟨proxyAddr (c % cf.n), netAddr (c % cf.n), cfgAddr (c % cf.n)⟩ := by
    rw [hmod, Int.toNat_natCast]; exact cl_server_val_get hmS
  icases ownSlice_elem_acc (sint.Z (W64 (c : Int) % W64 (cf.n : Int))) _ v.Servers' DFrac.discard
    _ hk0 hlk $$ Hss with ⟨#Hel, -⟩
  iStructNamed Hel
  have hb : 0 ≤ sint.Z (W64 (c : Int) % W64 (cf.n : Int)) ∧
      sint.Z (W64 (c : Int) % W64 (cf.n : Int)) < sint.Z v.Servers'.len := ⟨hk0, hkl⟩
  have hnz : uint.Z (W64 (cf.n : Int)) ≠ 0 := by word
  simp only [confV]
  repeat (first | (simp only [hb, hnz, _root_.and_self, ↓reduceIte]) | wp_auto)
  ihave #Htcp : (isPkgInit (PROP := IProp GF) pkg_id.rabia.internal.tcp) $$ []
  · iPkgInit
  have hcw : (W32 (uint.Z (W64 (c : Int)))).toNat = c := by word
  wp_apply (wp_ClientTcpInit γ cf (W32 (uint.Z (W64 (c : Int)))) (proxyAddr (c % cf.n))
    (by rw [hcw]; exact hc)) $$ [$Htcp $Hconf] as %t ⟨%γc, #Hchs, Hprod, Hown⟩
  rw [hcw]
  ihave Hest1 := (BigSepL.bigSepL_lookup (i := c % cf.n)
    (by rw [List.getElem?_range hmS])) $$ Hest
  try wp_auto
  try wp_auto
  iapply wp_fupd
  wp_apply (wp_ClientTCP_Connect γ cf c γc t hc) $$ [$Htcp $Hconf $Hsh $Hcfg $Hown $Hest1]
  try wp_auto
  iStructNamed «$r0»
  irename t => Htf
  irename mu => Hmuf
  ipersist Htf
  ipersist Hmuf
  ihave Hused := _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.remote.budUsed_zero (Gg := hG.goose_globalGS) (cliAddr c)
  ihave Hat : clientAt γ c «$r0_ptr» γc $$ [next Hprod HK Hused]
  · unfold clientAt
    iexists 0, [], []
    iframe Hprod HK Hused
    isplitr
    · ipureintro; exact ⟨rfl, by omega, fun m hm => absurd hm (by simp)⟩
    rw [show (W32 ((0 : Nat) : Int) : w32) = 0 from rfl]
    iexact next
  imod sync.init_Mutex (clientAt γ c «$r0_ptr» γc) ⊤ _ $$ «$v2» [Hat] with #Hlock
  · inext; iexact Hat
  imodintro
  iapply HΦ
  unfold is_sys
  isplitr
  · ipureintro; exact hbud
  iexists t, «$v2_ptr», γc, cf
  iframe #

open github_com.mit_pdos.etcd_grove.examples.lib.remote in
/-- `runClient(d, c)` (`c < nC`, `d` the well-formed deployment): the configuration, the client's
system (`mkClient`), then `remote.ServeClient` at its serve address; it never returns. -/
theorem runClient.wp_proof (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_ServeClient : github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient.spec
      (GF := GF) (hG := hG) (I := KIn) (O := KOut))
    (wp_waitConf : waitConf.spec (GF := GF)) (wp_mkClient : mkClient.spec (GF := GF))
    (wp_Op : Op.spec (GF := GF)) (wp_attempt' : attempt.spec (GF := GF))
    (γ : Names) (c : Nat) (σ : GMap GoString Bool) (v : rabia.examples.rabianet.Deployment)
    (hc : c < nC) (hbud : ρ.bud (cliAddr c) = some 24) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet ∗
        rabia_dist.deployRepr v RbCfg.cfgD ∗ cliCore γ c ∗
        ownGoState (hG := hG.goose_localGS.goose_go_stateGS) σ ∗
        remoteAddr (Gg := hG.goose_globalGS) (kvR γ) (cliAddr c) ∗
        mapCtx (Gg := hG.goose_globalGS) (I := KIn) }}
      (App (App (Val (@! rabia.examples.rabianet.runClient)) (Val #v)) (Val #(W64 c)))
    {{ RET #(); False }} := by
  wp_start as ⟨#Hrepr, Hcore, Hσ, #Hra, #Hmap⟩
  have hc32 := lt_w32_of_lt_nC hc
  have hS := maxS_le
  ihave %Hlens := rabia_dist.deployRepr_lens v RbCfg.cfgD $$ Hrepr
  obtain ⟨hls, hls0, hlc, hlc0⟩ := Hlens
  ihave #Hsh : shared γ $$ [Hcore]
  · unfold cliCore; icases Hcore with ⟨#H, -⟩; iexact H
  ihave #Hproto := shared_cliCfgProto γ c hc $$ Hsh
  ihave #Hrp : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  ihave #Hrepr' := Hrepr
  iunfold rabia_dist.deployRepr at Hrepr'
  icases Hrepr' with ⟨-, #Hcs⟩
  have hcz : sint.Z (W64 (c : Int)) = (c : Int) := by word
  have hk0 : 0 ≤ sint.Z (W64 (c : Int)) := by rw [hcz]; omega
  have hkl : sint.Z (W64 (c : Int)) < sint.Z v.Clients'.len := by
    have h1 : nC = (sint.Z v.Clients'.len).toNat := hlc
    rw [hcz]; omega
  have hlk : (RbCfg.cfgD.clients.map rabia_dist.ClientAddrs.val)[(sint.Z (W64 (c : Int))).toNat]? =
      some ⟨cliAddr c, cliCfgAddr c⟩ := by
    rw [hcz, Int.toNat_natCast]; exact client_val_get hc
  icases ownSlice_elem_acc (sint.Z (W64 (c : Int))) _ v.Clients' DFrac.discard _ hk0 hlk $$ Hcs
    with ⟨#Hel, -⟩
  iStructNamed Hel
  have hb : 0 ≤ sint.Z (W64 (c : Int)) ∧ sint.Z (W64 (c : Int)) < sint.Z v.Clients'.len :=
    ⟨hk0, hkl⟩
  have hns : v.Servers'.len = W64 (maxS : Int) := by
    have h1 : maxS = (sint.Z v.Servers'.len).toNat := hls
    have hz : sint.Z v.Servers'.len = (maxS : Int) := by omega
    word
  repeat (first | (simp only [hb, _root_.and_self, ↓reduceIte]) | wp_auto)
  rw [hns]
  wp_apply wp_waitConf γ (cliCfgAddr c) $$ [] as %cv ⟨%cf, %Hv, #Hcfg⟩
  · iframe #
  subst Hv
  wp_apply wp_mkClient γ v cf c σ hc hbud $$ [$Hpkg $Hrepr $Hcfg $Hcore $Hσ] as %l #Hsys
  irename sys => Hsysp
  ipersist Hsysp
  irename c => Hcp
  ipersist Hcp
  repeat (first | (simp only [hb, _root_.and_self, ↓reduceIte]) | wp_auto)
  wp_apply (wp_Codec γ) as %cd #Hcd
  wp_apply wp_attempt' as %d -
  try wp_auto
  wp_apply wp_ServeClient (RBase.svc (Gg := hG.goose_globalGS) (kvR γ)) _ _ _ _ cd d
    (fun sys => iprop(⌜sys = interface.mkOk (go.GoType.PointerType Sys.ty) #l⌝ ∗ is_sys γ c l))
    $$ [] as ⟨⟩
  iframe #
  isplit
  · iapply codecOk_wireOk $$ Hcd
  isplit
  · -- the operation: client `c`'s request
    iapply opMaybe_svcOp
    iapply opMaybe_ofValues
    unfold opMaybeV
    iintro %sys %i %Φo
    iintro !> %Φr ⟨⟨%Hsys, #Hs⟩, HL, Hu⟩ HΦr
    subst Hsys
    ihave HAU := slotUpd_opAU γ i Φo $$ HL
    simp only [kvR.vals, inV]
    wp_auto
    rw [← kvInV_inVal]
    wp_apply wp_Op γ c l i.1 (fun _ _ o => Φo (clampO o)) hc i.2.1 $$ [$Hpkg $Hs $HAU $Hu]
      as %o Ho
    try wp_auto
    iapply HΦr
    isplitr
    · iframe #
    icases Ho with (%Ho | ⟨%σ, %σ', %out, %Hout, HQ⟩)
    · subst Ho
      iright; ipureintro; rfl
    · obtain ⟨rfl, -, hok⟩ := Hout
      ileft
      iexists clampO out
      iframe HQ
      ipureintro
      rw [clampO_val out hok, kvOutV_outVal]
  · -- the client's system
    iintro %Φr HΦr
    wp_auto
    iapply HΦr
    iframe #
    ipureintro; rfl

/-- `Client(d, c)` (`Client.spec`). -/
theorem Client.wp_proof
    (wp_WellFormed : rabia.examples.rabianet.WellFormed.spec (GF := GF) (hG := hG))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_ServeClient : github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient.spec
      (GF := GF) (hG := hG) (I := KIn) (O := KOut))
    (wp_waitConf : waitConf.spec (GF := GF)) (wp_mkClient : mkClient.spec (GF := GF))
    (wp_Op : Op.spec (GF := GF)) (wp_attempt' : attempt.spec (GF := GF)) :
    Client.spec (GF := GF) (hG := hG) := by
  intro γ c σ v hc hbud
  wp_start as ⟨#Hrepr, Hcore, Hσ, #Hra, #Hmap⟩
  have hc32 := lt_w32_of_lt_nC hc
  ihave %Hlens := rabia_dist.deployRepr_lens v RbCfg.cfgD $$ Hrepr
  obtain ⟨hls, hls0, hlc, hlc0⟩ := Hlens
  have hlz : sint.Z v.Clients'.len = (nC : Int) := by
    have h1 : nC = (sint.Z v.Clients'.len).toNat := hlc
    omega
  have hC := nC_le27
  wp_auto
  wp_apply wp_WellFormed v RbCfg.cfgD $$ [Hrepr]
  · iframe #
  rw [decide_eq_true RbCfg.cfgWF]
  wp_auto
  wp_if_destruct
  · exfalso
    word
  try wp_auto
  wp_apply (runClient.wp_proof wp_Codec wp_ServeClient wp_waitConf wp_mkClient wp_Op wp_attempt'
    γ c σ v hc hbud) $$ [$Hpkg $Hrepr $Hcore $Hσ $Hra $Hmap] as Hf
  iexfalso; iexact Hf

end proof

end Perennial.rabia.examples.rabianet
