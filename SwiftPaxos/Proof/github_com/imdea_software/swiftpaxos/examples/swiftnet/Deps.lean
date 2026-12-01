/-
The network callees of the driver's own code (`swiftnet.go`; notes/swiftpaxos-plain-plan.md):
`net`'s `Dial`, `Listen`, `Listener.Accept`, `Conn.{Read,Write,Close}` (`Net/Spec/net/*`) and
`io.ReadFull` over a connection (`io.ReadFull.specLt`, Net's `net/ConnRead.lean`: the condition
asked only of the reads `io.ReadAtLeast` makes), as hypotheses of the driver's proofs
(`SwNetDeps`), linked in `Link.lean` (CLAUDE.md, "Import tiers": a proof sees its callees through
their specs); the driver's own specs its proofs share (`awaitConf.spec`, `sendConf.spec`); and the
configuration protocol's address facts over the deployment (`SwCfg`): each plain address in one
list, once (`count_plain`, from `WF.nodup`), so each address's protocols (`protoP_conf`,
`protoP_clientConf`, `protoP_clientStart`, `protoP_replica`), `confEnv` from `common`, `ownLis`,
the start port's protocol laws. (Was `KitDeps.lean`, over the kit's literal addresses.)
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.ServersDefs
public import Net.Proof.net.ConnRead
public import Net.Spec.net.Dial
public import Net.Spec.net.Listen
public import Net.Spec.net.Listener__Accept
public import Net.Spec.net.Conn__Read
public import Net.Spec.net.Conn__Write
public import Net.Spec.net.Conn__Close
public import Net.Proof.net.AtAddr
public import GooseLang.Ext.Net.Decide
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.net.wire.Pkg

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256

section deps
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics]
variable [net.Assumptions] [io.Assumptions] [π : NetProtoGS]

/-- The network callees of the driver's code (see the file header). -/
structure SwNetDeps : Prop where
  dial : net.Dial.spec (GF := netDistGF) (hG := hG)
  listen : net.Listen.spec (GF := netDistGF) (hG := hG)
  accept : net.Listener.Accept.spec (GF := netDistGF) (hG := hG)
  read : net.Conn.Read.spec (GF := netDistGF) (hG := hG)
  write : net.Conn.Write.spec (GF := netDistGF) (hG := hG)
  close : net.Conn.Close.spec (GF := netDistGF) (hG := hG)
  readFullLt : net.io.ReadFull.specLt (GF := netDistGF) (hG := hG)

/-- The listener `li` (`l`) at `a`, open, with its address (what `Listen` gives at a valid
address). -/
def ownLis (li : GoInterface) (l : w64) (a : GoString) : IProp netDistGF :=
  iprop(net.isListener li l ∗ netLis (extLocalGS netExt (L := hG.goose_localGS)) l a true ∗
    netLisAt (extLocalGS netExt (L := hG.goose_localGS)) l a)

end deps

section conf
variable [GoGlobalContext] [G : GooseGlobalGS .hasLC netDistGF] [π : NetProtoGS]
variable [SwiftNetPkgState netDistGF] [SwCfg]

/-- `conf.startP` is prefix-closed. -/
theorem conf.startP_closed (γ : SwiftNames netDistGF) : ProtoPrefixClosed (conf.startP γ) where
  nil cid := by
    unfold conf.startP
    iintro !>
    ileft; ipureintro; rfl
  pre cid a b h := by
    unfold conf.startP
    iintro #(%Hb | ⟨%c, #Hc, #Hr, %Hb⟩)
    · iintro !>; ileft; ipureintro; subst Hb; exact List.prefix_nil.mp h
    · iintro !>; iright; iexists c; iframe Hc Hr; ipureintro; exact h.trans Hb

/-- What a client node's start port's reader has read, `confLen` bytes of it: a configuration's
encoding with no change, and every predicted node's registration. -/
theorem conf.startP_full (γ : SwiftNames netDistGF) (cid : Nat) (bs : List w8)
    (hl : bs.length = confLen) :
    conf.startP γ cid bs ⊢ ∃ c cs, conf.is γ c ∗ sp.allPredsReg γ.sp γ.conf ∗
      ⌜bs = c.encodeC cs ∧ c.valid ∧ c.changesOk cs ∧ cs = []⌝ := by
  unfold conf.startP
  iintro (%Hb | ⟨%c, #Hc, #Hr, %Hb⟩)
  · subst Hb; simp [confLen, maxChanges] at hl
  · ihave %Hv := ((conf.is_confIs γ c).1.trans (confIs_valid γ.conf c)) $$ Hc
    iexists c, []
    iframe Hc Hr
    ipureintro
    refine ⟨?_, Hv, ⟨by simp [maxChanges], by simp⟩, rfl⟩
    exact Hb.eq_of_length (by rw [hl]; exact (Conf.encodeC_length c []).symm)

end conf

/-! ## The plain addresses' lists: each address in one of them, once -/

section lists
variable [SwCfg]

/-- Every address once among the clients' configuration and start addresses, the servers'
configuration addresses and the replicas' addresses (`count_sw`, from `WF.nodup`). -/
theorem count_plain (x : GoString) :
    clientConfAddrs.count x + clientStartAddrs.count x + confAddrs.count x +
      replicaAddrs.count x ≤ 1 := by
  have h := count_sw x
  simp only [swAddrs, swStartAddrs, plainAddrs, List.count_append] at h
  omega

theorem not_mem_of_count {l1 l2 : List GoString} {x : GoString}
    (h : l1.count x + l2.count x ≤ 1) (hx : x ∈ l1) : x ∉ l2 := fun h2 => by
  have := List.count_pos_iff.2 hx
  have := List.count_pos_iff.2 h2
  omega

/-- The index of an element of a list with no repeats. -/
theorem idxOf?_of_nodup {l : List GoString} (hn : l.Nodup) {k : Nat} {a : GoString}
    (h : l[k]? = some a) : l.idxOf? a = some k := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.idxOf?_eq_some_iff.2 ⟨hk, rfl, fun j hj e => by
    have := (hn.getElem_inj (hi := by omega) (hj := hk)).1 e
    omega⟩

theorem clientConfAddrs_nodup : clientConfAddrs.Nodup :=
  List.nodup_iff_count.2 fun x => by have := count_plain x; omega

theorem clientStartAddrs_nodup : clientStartAddrs.Nodup :=
  List.nodup_iff_count.2 fun x => by have := count_plain x; omega

theorem confAddrs_nodup : confAddrs.Nodup :=
  List.nodup_iff_count.2 fun x => by have := count_plain x; omega

/-- What an address of each kind is not. -/
theorem conf_not_clientConf {a : GoString} (h : a ∈ confAddrs) : a ∉ clientConfAddrs :=
  not_mem_of_count (by have := count_plain a; omega) h

theorem conf_not_clientStart {a : GoString} (h : a ∈ confAddrs) : a ∉ clientStartAddrs :=
  not_mem_of_count (by have := count_plain a; omega) h

theorem clientConf_not_conf {a : GoString} (h : a ∈ clientConfAddrs) : a ∉ confAddrs :=
  not_mem_of_count (by have := count_plain a; omega) h

theorem clientConf_not_clientStart {a : GoString} (h : a ∈ clientConfAddrs) :
    a ∉ clientStartAddrs :=
  not_mem_of_count (by have := count_plain a; omega) h

theorem clientStart_not_conf {a : GoString} (h : a ∈ clientStartAddrs) : a ∉ confAddrs :=
  not_mem_of_count (by have := count_plain a; omega) h

theorem clientStart_not_clientConf {a : GoString} (h : a ∈ clientStartAddrs) :
    a ∉ clientConfAddrs :=
  not_mem_of_count (by have := count_plain a; omega) h

theorem replica_not_conf {a : GoString} (h : a ∈ replicaAddrs) : a ∉ confAddrs :=
  not_mem_of_count (by have := count_plain a; omega) h

theorem replica_not_clientConf {a : GoString} (h : a ∈ replicaAddrs) : a ∉ clientConfAddrs :=
  not_mem_of_count (by have := count_plain a; omega) h

theorem replica_not_clientStart {a : GoString} (h : a ∈ replicaAddrs) : a ∉ clientStartAddrs :=
  not_mem_of_count (by have := count_plain a; omega) h

/-- Replica `i`'s addresses, by list. -/
theorem replica_get {i : Nat} (hi : i < nReplicas) :
    ∃ s : swiftpaxos_dist.ServerAddrs, SwCfg.cfgD.replicas[i]? = some s ∧
      replicaAddrs[i]? = some s.addr ∧ confAddrs[i + 1]? = some s.conf ∧
      replicaRpcAddrs[i]? = some (swiftpaxos_dist.rpcAddrOf s.addr) := by
  obtain ⟨s, hs⟩ : ∃ s, SwCfg.cfgD.replicas[i]? = some s :=
    ⟨_, List.getElem?_eq_getElem (by simpa [nReplicas] using hi)⟩
  refine ⟨s, hs, ?_, ?_, ?_⟩
  · simp [replicaAddrs, swiftpaxos_dist.Deployment.replicaAddrs, hs]
  · simp [confAddrs, hs]
  · simp [replicaRpcAddrs, swiftpaxos_dist.Deployment.rpcAddrs,
      swiftpaxos_dist.Deployment.replicaAddrs, hs]

/-- Client `c`'s addresses, by list. -/
theorem client_get {c : Nat} (hc : c < nClients) :
    ∃ ca : swiftpaxos_dist.ClientAddrs, SwCfg.cfgD.clients[c]? = some ca ∧
      clientAddrs[c]? = some ca.serve ∧ clientConfAddrs[c]? = some ca.conf ∧
      clientStartAddrs[c]? = some ca.start := by
  obtain ⟨ca, hca⟩ : ∃ ca, SwCfg.cfgD.clients[c]? = some ca :=
    ⟨_, List.getElem?_eq_getElem (by simpa [nClients] using hc)⟩
  refine ⟨ca, hca, ?_, ?_, ?_⟩
  · simp [clientAddrs, swiftpaxos_dist.Deployment.serveAddrs, hca]
  · simp [clientConfAddrs, hca]
  · simp [clientStartAddrs, hca]

end lists

section protos
variable [GoGlobalContext] [G : GooseGlobalGS .hasLC netDistGF] [SwiftNetPkgState netDistGF]
variable [SwCfg]

/-! ## The configuration ports' protocols -/

/-- The acknowledgment protocol of server `k`'s configuration address (`confAddrs[k]`): the
master's (`k = 0`) carries nothing, replica `k - 1`'s its registration. -/
def srvAckQ (γ : SwiftNames netDistGF) (k : Nat) : Proto netDistGF :=
  if k = 0 then conf.ackQ else conf.ackQP γ (sp.PNode.rep (k - 1))

/-- Server `k`'s configuration address: what its dialers write, what it acknowledges. -/
theorem protoP_conf (γ : SwiftNames netDistGF) (k : Nat) (a : GoString) (hk : confAddrs[k]? = some a) :
    protoP γ a = conf.dialP γ ∧ protoQ γ a = srvAckQ γ k := by
  have ha := List.mem_of_getElem? hk
  have hc : clientConfAddrs.idxOf? a = none := List.idxOf?_eq_none_iff.2 (conf_not_clientConf ha)
  have hs := conf_not_clientStart ha
  have hi := idxOf?_of_nodup confAddrs_nodup hk
  refine ⟨by unfold protoP; rw [if_pos ha], ?_⟩
  unfold protoQ srvAckQ
  rw [hc]
  dsimp only
  rw [if_neg hs, hi]
  cases k with
  | zero => rfl
  | succ k => rfl

/-- Client `c`'s configuration address. -/
theorem protoP_clientConf (γ : SwiftNames netDistGF) (c : Nat) (a : GoString)
    (hc : clientConfAddrs[c]? = some a) :
    protoP γ a = conf.dialPC γ ∧ protoQ γ a = conf.ackQP γ (sp.PNode.cl c) := by
  have ha := List.mem_of_getElem? hc
  have hi := idxOf?_of_nodup clientConfAddrs_nodup hc
  refine ⟨?_, ?_⟩
  · unfold protoP; rw [if_neg (clientConf_not_conf ha), if_pos ha]
  · unfold protoQ; rw [hi]

/-- Client `c`'s start address. -/
theorem protoP_clientStart (γ : SwiftNames netDistGF) (c : Nat) (a : GoString)
    (hc : clientStartAddrs[c]? = some a) :
    protoP γ a = conf.startP γ ∧ protoQ γ a = conf.ackQ := by
  have ha := List.mem_of_getElem? hc
  have hn : clientConfAddrs.idxOf? a = none :=
    List.idxOf?_eq_none_iff.2 (clientStart_not_clientConf ha)
  refine ⟨?_, ?_⟩
  · unfold protoP
    rw [if_neg (clientStart_not_conf ha), if_neg (clientStart_not_clientConf ha), if_pos ha]
  · unfold protoQ; rw [hn]; dsimp only; rw [if_pos ha]

/-- Replica `k`'s SwiftPaxos address: the protocol's. -/
theorem protoP_replica (γ : SwiftNames netDistGF) (k : Nat) (a : GoString)
    (hk : replicaAddrs[k]? = some a) :
    protoP γ a = sp.inP γ.sp γ.conf γ.mem ∧ protoQ γ a = sp.outQ γ.sp γ.conf γ.mem := by
  have ha := List.mem_of_getElem? hk
  have hi := replicaAddrs_idxOf hk
  have hn : clientConfAddrs.idxOf? a = none :=
    List.idxOf?_eq_none_iff.2 (replica_not_clientConf ha)
  have hn' : confAddrs.idxOf? a = none := List.idxOf?_eq_none_iff.2 (replica_not_conf ha)
  refine ⟨?_, ?_⟩
  · unfold protoP
    rw [if_neg (replica_not_conf ha), if_neg (replica_not_clientConf ha),
      if_neg (replica_not_clientStart ha), hi]
  · unfold protoQ; rw [hn]; dsimp only; rw [if_neg (replica_not_clientStart ha), hn', hi]

/-- What `configure` needs of the run (persistent; from `common`). -/
def confEnv (γ : SwiftNames netDistGF) : IProp netDistGF :=
  iprop(([∗list] k ↦ a ∈ confAddrs, addrProto a (conf.dialP γ) (srvAckQ γ k)) ∗
    ([∗list] c ↦ a ∈ clientConfAddrs, addrProto a (conf.dialPC γ)
      (conf.ackQP γ (sp.PNode.cl c))) ∗
    [∗list] a ∈ clientStartAddrs, addrProto a (conf.startP γ) conf.ackQ)

instance confEnv_persistent (γ : SwiftNames netDistGF) : Persistent (confEnv γ) := by
  unfold confEnv; infer_instance

theorem common_confEnv [RpcHttpAddr netDistGF] (γ : SwiftNames netDistGF) :
    common γ ⊢ confEnv γ := by
  unfold common confEnv
  iintro ⟨#Hpl, -, -, -, -⟩
  ihave ⟨#H2, #Hc⟩ := BigSepL.bigSepL_append.1 $$ Hpl
  ihave ⟨#Hcc, #Hcs⟩ := BigSepL.bigSepL_append.1 $$ H2
  isplitl
  · iapply BigSepL.bigSepL_mono _ $$ Hc
    intro k a hka
    obtain ⟨h1, h2⟩ := protoP_conf γ k a hka
    rw [h1, h2]
  isplitl
  · iapply BigSepL.bigSepL_mono _ $$ Hcc
    intro k a hka
    obtain ⟨h1, h2⟩ := protoP_clientConf γ k a hka
    rw [h1, h2]
  · iapply BigSepL.bigSepL_mono _ $$ Hcs
    intro k a hka
    obtain ⟨h1, h2⟩ := protoP_clientStart γ k a hka
    rw [h1, h2]

end protos

/-- An acknowledgment of a predicted node's configuration port: its registration. -/
theorem ackQP_reg [GoGlobalContext] [GooseGlobalGS .hasLC netDistGF] (γ : SwiftNames netDistGF)
    (n : sp.PNode) (cid : Nat) (ext : List w8) (h : [confAck] <+: ext) :
    conf.ackQP γ n cid ext ⊢ sp.predReg γ.sp n := by
  unfold conf.ackQP
  iintro ⟨-, (%He | #H)⟩
  · subst He; simp at h
  · iexact H


section netlemmas
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics]
variable [SwiftNetPkgState netDistGF] [examples.swiftnet.Assumptions]
variable [net.Assumptions] [io.Assumptions]

/-- `poll.ErrDeadlineExceeded`'s value, from the driver's initialization. -/
theorem swiftnet_ed_init :
    isPkgInit (PROP := IProp netDistGF) pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet ⊢
      ∃ ed : GoInterface, globalAddr internal.poll.ErrDeadlineExceeded ↦□ ed := by
  iintro #Hpkg
  ihave #Hpoll : (isPkgInit (PROP := IProp netDistGF) pkg_id.internal.poll) $$ []
  · iPkgInit
  iapply github_com.mit_pdos.etcd_grove.examples.net.wire.ed_of_poll $$ Hpoll

/-- `c.Close()` of a connection's end: it returns. -/
theorem wp_closeConn (D : SwNetDeps (hG := hG)) (t : Loc) (cn : Nat) (s : Bool) (a : GoString)
    (la ra : GoInterface) :
    {{ net.connAt t cn s a la ra ∗ connIs (Gg := hG.goose_globalGS) cn }}
      (App (Val #(methods (go.GoType.PointerType net.TCPConn.ty) go!"Close" #t)) (Val #()))
    {{ (err : GoInterface), RET #err; True }} := by
  iintro %Φ ⟨#Hca, #Hconn⟩ HΦ
  iapply D.close t cn s a la ra (fun _ => iprop(True)) $$ []
  · iframe Hca
    imod close_au cn s $$ Hconn with ⟨%st, %dd, Hst, Hdd, Hcl⟩
    imodintro
    iexists st, dd
    iframe Hst Hdd
    iintro %res %st' %d' %Hd' Hst Hdd
    imod Hcl $$ %res %st' %d' %Hd' Hst Hdd with -
    imodintro
    itrivial
  inext
  iintro %err -
  iapply HΦ; itrivial

/-- `c.Write(ls)` of the acknowledgment on an accepted end whose acceptor protocol allows it. -/
theorem wp_ack (D : SwNetDeps (hG := hG)) (t : Loc) (cn : Nat) (a : GoString)
    (la ra ed : GoInterface) (Q : Proto netDistGF) (ls : GoSlice) :
    {{ net.connAt t cn true a la ra ∗
        globalAddr internal.poll.ErrDeadlineExceeded ↦□ ed ∗
        □ Q cn ([] ++ [W8 107]) ∗ sendTok (Gg := hG.goose_globalGS) cn true Q [] ∗
        ls ↦* [W8 107] }}
      (App (Val #(methods (go.GoType.PointerType net.TCPConn.ty) go!"Write" #t)) (Val #ls))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); True }} := by
  iintro %Φ ⟨#Hca, #Hed, #HQ, Hsend, Hls⟩ HΦ
  iapply D.write t cn true a la ra ls [W8 107] (DFrac.own 1) ed
    (writeP cn true Q []) $$ [Hls Hsend]
  · ihave #Hpoll := net.connAt_poll _ _ _ _ _ _ $$ Hca
    iframe Hpoll Hca Hls Hed
    isplitl [Hsend]
    · iapply writeP_init $$ Hsend
    · iapply write_acc cn true Q [] [W8 107] $$ HQ
  inext
  iintro %n %err -
  iapply HΦ; itrivial

end netlemmas

section spec
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics]
variable [SwiftNetPkgState netDistGF] [examples.swiftnet.Assumptions] [SwCfg]

/-- `awaitConf(a, n, ch)` on a configuration address `a` (its protocols `P`, `Q`) of a deployment of
`n` replicas, with the future `ch` and the promise to fulfill it with a message of a configuration
of `n` replicas (`confMsg γ Ok' R`, `Ok'` = `Ok` and `c.n = n`: `decode`'s check), and `Pre`,
which the machine turns, with the first such message's `X`, into the acknowledgments' `A` and the
caller's `R` (`hclaim`) before the first acknowledgment: it never returns. A message of another
configuration is neither acknowledged nor handed on. -/
abbrev awaitConf.spec : Prop :=
  ∀ (γ : SwiftNames netDistGF) (a : GoString) (n : Nat) (ch : Loc) (γf : FutureNames)
    (P Q : Proto netDistGF) (Ok : Conf → List Change → Prop) (Pre A R X : IProp netDistGF),
  n < 2 ^ 64 → ProtoPrefixClosed P →
  (∀ cid bs, bs.length = confLen → P cid bs ⊢ ∃ c cs, conf.is γ c ∗ X ∗
      ⌜bs = c.encodeC cs ∧ c.valid ∧ c.changesOk cs ∧ Ok c cs⌝) →
  (∀ cid, A ⊢ Q cid [confAck]) →
  (⊢ isPkgInit (PROP := IProp netDistGF)
      pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet -∗ Pre -∗ X ={⊤}=∗ □ A ∗ R) →
  {{ isPkgInit (PROP := IProp netDistGF)
        pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet ∗
      addrProto (Gg := hG.goose_globalGS) a P Q ∗
      isFuture examples.swiftnet.msg γf ch ∗
      Fulfill γf (confMsg γ (fun c cs => Ok c cs ∧ c.n = n) R) ∗ Pre }}
    (App (App (App (Val (@! examples.swiftnet.awaitConf)) (Val #a)) (Val #(W64 (n : Int))))
      (Val #ch))
  {{ RET #(); False }}

/-- `sendConf(a, b)`: the message `bs` meets `a`'s dialers' protocol; an acknowledgment carries
`a`'s acceptors' protocol of a reply starting with `confAck`. -/
abbrev sendConf.spec : Prop :=
  ∀ (a : GoString) (b : GoSlice) (bs : List w8) (P Q : Proto netDistGF),
  {{ isPkgInit (PROP := IProp netDistGF)
        pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet ∗
      addrProto (Gg := hG.goose_globalGS) a P Q ∗ □ (∀ cid, P cid bs) ∗ b ↦* bs }}
    (App (App (Val (@! examples.swiftnet.sendConf)) (Val #a)) (Val #b))
  {{ (ok : Bool), RET #ok;
      if ok then ∃ (cid : Nat) (ext : List w8), ⌜[confAck] <+: ext⌝ ∗ □ Q cid ext else True }}

end spec

end Perennial.github_com.imdea_software.swiftpaxos
