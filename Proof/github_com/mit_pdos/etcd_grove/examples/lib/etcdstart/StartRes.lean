/- Lean-first (no Rocq counterpart).

# The members' start bundles (hub plan step 7, 2026-11-05; `notes/spec-first-plan.md`, "Step 7
Scope" and "Step 7 Draft")

What a member's starters take of the program's start resources, as three sealed bundles
(`@[no_expose]`; callers use the laws below, never the bodies; only `etcdstart`'s own proofs
`import all` this module, `etc/import-all.txt`):

* `memberStartRes name a`: what a `Main` takes per member, from program start (`startRights`): (wal-link
  P2) its WAL area and data directory fresh (`memberAreasFresh (memberDataDir name)`, allocated at
  adequacy from the member's `fsExt` roots, `WalAreas.lean`; since 2026-11-24 no `dataDirFresh`, which
  `bootstrap`'s slot no longer takes: program start's tokens are dropped, `memberStartRes_intro`), and, for each address the
  program listens on for the member (`a : MemberAddrs`), the right to listen on it (`netAddrFree`);
  the peer address also dialed directly (`http.proxyOk`, a loopback literal; until #84 S3, 2026-12-04, its HTTP
  protocol unregistered, `httpProtoFree`); and (2026-12-24) the program's start is over (`startOver`:
  adequacy gives the package state up after the program's initialization), so that the variables `main` may set at its
  start (rafthttp's timeouts) are read-only.
* `memberFreshRes name a γn`: what a first-start starter takes, after the cluster's network
  allocation (`alloc1`, `alloc3`): the same, the peer address's protocol reserved for the raft
  protocol of the network `γn` (`raftPeerAt γn p`; until 2026-12-04 the right `httpProtoOwn`), and (2026-11-24) its net
  protocols set to net/http's, the right to listen at it now `http.httpAddrFree p` (`http.reserveAddr_at`;
  `notes/axiom-review/http-reserve-addrproto.md`); and (lease 7(b) Phase B, 2026-12-11) every listed peer URL of the
  network answering its raft protocol (`peerAddrsOk γn`, persistent: the allocation's, for `NewServer`'s `#Hpao`).
* `memberRestartRes name a γn γ ρ id`: what a restart starter takes, what a member's stop gives back:
  the member's disk image in its data directory `memberDataDir name` (`srvDiskImage`, which holds the
  WAL's and the backend's files), and the same addresses' rights as `memberFreshRes`.

The addresses are optional (D3): the one-member examples listen on a client address only, and the
closed theorems' address lists (`HAs`) name only what the program listens on.

**The laws.** The introduction from program start's three lists, up to order
(`memberStartRes_intro`, D2; packaged as `etcd_adequate_members`, `AdequacyMembers.lean`); the network's
allocation (`alloc3`, `Alloc3.lean`, `memberStartRes_over` for the start being over, and `memberStartRes_fresh` for a member without a peer
address); narrow eliminations into what each consumer takes (`_client`: the client address's
listen right, to `Serve`; `_peer`: the peer address's listen right and protocol, to the member's
raft listener; `_raft`: the raft names a restart bundle's image
records; `_boot`: the WAL's boot slot `wal.bootRes`, to `NewServer`, or the restart's disk
image), each giving back the rest of the bundle at the smaller `MemberAddrs`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Stream
public import Proof.net.InvNet
public import Proof.runtime.StartCell
public import Proof.net.http.AddrNet
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.MemberNet

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-- **The addresses the program listens on for a member**: its peer address (served with raft's
HTTP protocol) and its client address, each optional (D3). -/
structure MemberAddrs where
  peer : Option GoString := none
  client : Option GoString := none

/-- The addresses of `a`, peer first. -/
def MemberAddrs.addrs (a : MemberAddrs) : List GoString := a.peer.toList ++ a.client.toList

-- (2026-11-19) `memberDataDir` moved to `storage/WalLayout.lean`: absolute, `/tmp/etcd-grove-data/<name>.etcd`
-- (`notes/datadir-relative-unsat.md`); until then this abbreviation, `name ++ ".etcd"`, relative.


section start
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **What a `Main` takes per member** (program start's resources; see the file header). -/
@[no_expose] def memberStartRes (name : GoString) (a : MemberAddrs) : IProp GF :=
  iprop(⌜EtcdVerifyOff (GF := GF)⌝ ∗ memberAreasFresh (memberDataDir name) ∗
    (match a.peer with | some p => netAddrFree p ∗ http.proxyOk p | none => emp) ∗
    (match a.client with | some c => netAddrFree c | none => emp) ∗ startOver)

end start

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The peer address `p` answers the raft protocol of the network `γn`** (persistent), whose claims say that a
member may answer the peers' `/leases/internal` (`NetPayload.lans`): what serving etcd's peer handler at `p` takes
(`EtcdServer.RaftHandler.spec`, whose handler answers it). -/
def raftPeerAt (γn : NetNames GF) (p : GoString) : IProp GF :=
  iprop(⌜γn.N.lans⌝ ∗ http.httpProtoAtG p (raftProto (netRh γn)))

instance raftPeerAt_persistent (γn : NetNames GF) (p : GoString) : Persistent (raftPeerAt γn p) := by
  unfold raftPeerAt; infer_instance

theorem raftPeerAt_intro (γn : NetNames GF) (p : GoString) (h : γn.N.lans) :
    http.httpProtoAtG p (raftProto (netRh γn)) ⊢ raftPeerAt γn p := by
  unfold raftPeerAt
  iintro H
  iframe H
  ipureintro; exact h

/-- **What a first-start starter takes** (see the file header): the peer's protocol reserved at
the cluster's network `γn`. -/
@[no_expose] def memberFreshRes (name : GoString) (a : MemberAddrs) (γn : NetNames GF) :
    IProp GF :=
  iprop(⌜EtcdVerifyOff (GF := GF)⌝ ∗ memberAreasFresh (memberDataDir name) ∗
    (match a.peer with
      | some p => http.httpAddrFree p ∗ raftPeerAt γn p
      | none => emp) ∗
    (match a.client with | some c => netAddrFree c | none => emp) ∗
    peerAddrsOk γn)

/-- **What a restart starter takes** (see the file header): what the member's stop gave back. -/
@[no_expose] def memberRestartRes (name : GoString) (a : MemberAddrs) (γn : NetNames GF)
    (γ : SrvRaft) (ρ : ReqNames) (id : w64) : IProp GF :=
  iprop(srvDiskImage γ ρ id (memberDataDir name) ∗
    (match a.peer with
      | some p => http.httpAddrFree p ∗ raftPeerAt γn p
      | none => emp) ∗
    (match a.client with | some c => netAddrFree c | none => emp) ∗
    peerAddrsOk γn)

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ## L1: the eliminations -/

/-- **A member without a peer address needs no network allocation**: its start bundle is its
fresh bundle at any network. -/
theorem memberStartRes_fresh (n : GoString) (a : MemberAddrs) (γn : NetNames GF)
    (h : a.peer = none) :
    memberStartRes (GF := GF) n a ∗ peerAddrsOk γn ⊢ memberFreshRes n a γn := by
  unfold memberStartRes memberFreshRes
  rw [h]
  iintro ⟨⟨#Hv, Ha, Hp, Hc, -⟩, #Hpao⟩
  iframe; try iframe #

/-- **The client address's listen right, out of a fresh bundle** (to the member's client
listener). -/
theorem memberFreshRes_client (n : GoString) (a : MemberAddrs) (γn : NetNames GF) (c : GoString)
    (h : a.client = some c) :
    memberFreshRes (GF := GF) n a γn ⊢ netAddrFree c ∗ memberFreshRes n { a with client := none } γn := by
  unfold memberFreshRes
  rw [h]
  iintro ⟨#Hv, Ha, Hp, Hc, #Hpao⟩
  iframe; try iframe #

/-- **The peer address's listen right and raft protocol, out of a fresh bundle** (to the member's
raft listener, `net.Listen` and `http.Serve`). -/
theorem memberFreshRes_peer (n : GoString) (a : MemberAddrs) (γn : NetNames GF) (p : GoString)
    (h : a.peer = some p) :
    memberFreshRes (GF := GF) n a γn ⊢
      (http.httpAddrFree p ∗ raftPeerAt γn p) ∗
        memberFreshRes n { a with peer := none } γn := by
  unfold memberFreshRes
  rw [h]
  iintro ⟨#Hv, Ha, Hp, Hc, #Hpao⟩
  iframe; try iframe #

/-- **The peer address's listen right and raft protocol, out of a restart bundle**. -/
theorem memberRestartRes_peer (n : GoString) (a : MemberAddrs) (γn : NetNames GF) (γ : SrvRaft)
    (ρ : ReqNames) (id : w64) (p : GoString) (h : a.peer = some p) :
    memberRestartRes (GF := GF) n a γn γ ρ id ⊢
      (http.httpAddrFree p ∗ raftPeerAt γn p) ∗
        memberRestartRes n { a with peer := none } γn γ ρ id := by
  unfold memberRestartRes
  rw [h]
  iintro ⟨Hw, Hp, Hc, #Hpao⟩
  iframe; try iframe #

/-- **The restart's disk image, out of a restart bundle without addresses** (to `NewServer`'s
restart path; the restart contract's input slot when the restart owner defines one). -/
theorem memberRestartRes_boot (n : GoString) (γn : NetNames GF) (γ : SrvRaft) (ρ : ReqNames)
    (id : w64) :
    memberRestartRes (GF := GF) n {} γn γ ρ id ⊢ srvDiskImage γ ρ id (memberDataDir n) := by
  unfold memberRestartRes
  iintro ⟨Hd, -, -, -⟩
  iexact Hd

/-- **The raft names a restart bundle's image records** (`srvDiskImage_raft`; hub step 8, E4):
the restarted member's cluster's. -/
theorem memberRestartRes_raft (n : GoString) (a : MemberAddrs) (γn : NetNames GF) (γ : SrvRaft)
    (ρ : ReqNames) (id : w64) :
    memberRestartRes (GF := GF) n a γn γ ρ id ⊢
      ⌜ρ.rd.raft.raft = γ⌝ ∗ memberRestartRes n a γn γ ρ id := by
  unfold memberRestartRes
  iintro ⟨Hd, Hp, Hc, #Hpao⟩
  icases srvDiskImage_raft γ ρ id _ $$ Hd with ⟨%H, Hd⟩
  isplitr
  · ipureintro; exact H
  iframe; try iframe #

/-- **A restart bundle, from a member's stop** (its disk image in the data directory
`memberDataDir n`, and its peer address's listen right and raft protocol). -/
theorem memberRestartRes_intro (n : GoString) (p : GoString) (γn : NetNames GF) (γ : SrvRaft)
    (ρ : ReqNames) (id : w64) :
    srvDiskImage (GF := GF) γ ρ id (memberDataDir n) ∗ http.httpAddrFree p ∗
        raftPeerAt γn p ∗ peerAddrsOk γn ⊢
      memberRestartRes n { peer := some p } γn γ ρ id := by
  unfold memberRestartRes
  simp only
  iintro ⟨Hd, Ha, Ho, #Hpao⟩
  iframe; try iframe #

/-- **A restart bundle without addresses, from a member's stop** (restart S7.5: a member that serves
no address, `restart1`'s): its disk image in the data directory `memberDataDir n` alone. -/
theorem memberRestartRes_intro0 (n : GoString) (γn : NetNames GF) (γ : SrvRaft) (ρ : ReqNames)
    (id : w64) :
    srvDiskImage (GF := GF) γ ρ id (memberDataDir n) ∗ peerAddrsOk γn ⊢ memberRestartRes n {} γn γ ρ id := by
  unfold memberRestartRes
  simp only
  iintro ⟨Hd, #Hpao⟩
  iframe Hd; iframe #
  try isplitl
  all_goals iempintro

/-- (lease 7(b) Phase B, 2026-12-11) **The network's peer URLs' protocol, out of a restart bundle** (persistent; to
`NewServer`'s `#Hpao`). -/
theorem memberRestartRes_net (n : GoString) (a : MemberAddrs) (γn : NetNames GF) (γ : SrvRaft) (ρ : ReqNames)
    (id : w64) :
    memberRestartRes (GF := GF) n a γn γ ρ id ⊢ peerAddrsOk γn ∗ memberRestartRes n a γn γ ρ id := by
  unfold memberRestartRes
  iintro ⟨Hd, Hp, Hc, #Hpao⟩
  iframe; try iframe #

/-- (lease 7(b) Phase B (A), 2026-12-11) **A one-member start bundle with its peer address, its fresh bundle without
it**: the member's peer address `p`, the only host of the one-member directory `dirOne id ("http://" ++ p)` of the
network `γn`, is reserved for the network's raft protocol (`http.reserveAddr_at`), which makes `peerAddrsOk γn`; the
right to listen at it is dropped (a one-member program serves no raft handler: a request to it fails to dial). -/
theorem memberStartRes_fresh1 (n p : GoString) (c : Option GoString) (γn : NetNames GF) (id : w64)
    (hd : γn.dir = dirOne id (go!"http://" ++ p)) :
    memberStartRes (GF := GF) n ⟨some p, c⟩ ={⊤}=∗ memberFreshRes n ⟨none, c⟩ γn := by
  unfold memberStartRes memberFreshRes
  simp only
  iintro ⟨#Hv, Ha, ⟨Hf, #Hx⟩, Hc, -⟩
  imod (http.reserveAddr_at ⊤ p (raftProto (netRh γn)) (raftProto_srvOk _) (raftProto_namesOnlyOk _)) $$ Hf Hx
    with ⟨#Hat, -, -⟩
  imodintro
  iframe Ha Hc; iframe #
  iunfold peerAddrsOk
  iintro !> %i %h %Hm
  rw [hd] at Hm
  unfold dirOne at Hm
  split at Hm
  · have hh : h = p := List.append_cancel_left (List.mem_singleton.1 Hm)
    subst hh
    iexact Hat
  · simp at Hm

/-! ## L2: the WAL's boot slot -/

/-- **The WAL's boot slot, out of a fresh bundle without addresses** (to `NewServer`, through
`wal.bootRes_intro`): at a configuration whose data directory is `memberDataDir n` and whose dedicated
WAL directory is its (`srvWalDirOf`; wal-link P2, until then none). -/
theorem memberFreshRes_boot [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] (n : GoString) (γn : NetNames GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hd : cfg.DataDir' = memberDataDir n) (hw : cfg.DedicatedWALDir' = srvWalDirOf (memberDataDir n)) :
    memberFreshRes (GF := GF) n {} γn ⊢ wal.bootRes cfg := by
  unfold memberFreshRes
  iintro ⟨-, Ha, -, -, -⟩
  iapply wal.bootRes_intro _ _ hd hw
  iexact Ha

/-- (Sweep repairs 1, B4) **`ETCD_VERIFY` off, out of a fresh bundle** (to `NewServer`). -/
theorem memberFreshRes_verify (n : GoString) (a : MemberAddrs) (γn : NetNames GF) :
    memberFreshRes (GF := GF) n a γn ⊢ ⌜EtcdVerifyOff (GF := GF)⌝ ∗ memberFreshRes n a γn := by
  unfold memberFreshRes
  iintro ⟨#Hv, H⟩
  iframe; try iframe #

/-- (lease 7(b) Phase B, 2026-12-11) **The network's peer URLs' protocol, out of a fresh bundle** (persistent; to
`NewServer`'s `#Hpao`). -/
theorem memberFreshRes_net (n : GoString) (a : MemberAddrs) (γn : NetNames GF) :
    memberFreshRes (GF := GF) n a γn ⊢ peerAddrsOk γn ∗ memberFreshRes n a γn := by
  unfold memberFreshRes
  iintro ⟨#Hv, Ha, Hp, Hc, #Hpao⟩
  iframe; try iframe #

end laws

section startLaws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The client address's listen right, out of a start bundle** (to `Serve`). -/
theorem memberStartRes_client (n : GoString) (a : MemberAddrs) (c : GoString)
    (h : a.client = some c) :
    memberStartRes (GF := GF) n a ⊢ netAddrFree c ∗ memberStartRes n { a with client := none } := by
  unfold memberStartRes
  rw [h]
  iintro ⟨#Hv, Ha, Hp, Hc, #Hover⟩
  iframe; try iframe #

/-- (2026-12-24) **The program's start is over, out of a start bundle** (persistent; to the network's allocation, for
`netHttpOk`). -/
theorem memberStartRes_over (n : GoString) (a : MemberAddrs) :
    memberStartRes (GF := GF) n a ⊢ startOver ∗ memberStartRes n a := by
  unfold memberStartRes
  iintro ⟨#Hv, Ha, Hp, Hc, #Hover⟩
  iframe; try iframe #

/-- **The start bundle of a member that listens on no address, from its areas** (2026-11-24):
`ETCD_VERIFY` off, the member's fresh areas and the start being over (`StartOne.lean`'s `memberStartRes_one`). -/
theorem memberStartRes_areas (n : GoString) :
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗ memberAreasFresh (GF := GF) (memberDataDir n) ∗ startOver ⊢
      memberStartRes (GF := GF) n {} := by
  unfold memberStartRes
  simp only
  iintro ⟨#Hv, Ha, #Hover⟩
  iframe Ha; iframe #
  try isplitl
  all_goals iempintro

/-! ## L3: the introduction from program start -/

/-- One member's start bundle from its share of program start's lists. -/
private theorem memberStartRes_of_lists (n : GoString) (a : MemberAddrs) :
    ([∗list] x ∈ a.addrs, netAddrFree (GF := GF) x) ∗ ([∗list] x ∈ a.addrs, http.proxyOk (GF := GF) x) ∗
      dataDirFresh (GF := GF) (memberDataDir n) ∗ memberAreasFresh (GF := GF) (memberDataDir n) ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ startOver ⊢ memberStartRes n a := by
  unfold memberStartRes MemberAddrs.addrs
  obtain ⟨p, c⟩ := a
  cases p <;> cases c <;>
    simp only [Option.toList, List.nil_append, List.cons_append]
  · iintro ⟨-, -, -, Ha, #Hv, #Hover⟩
    iframe; try iframe #
  · iintro ⟨⟨Hc, -⟩, -, -, Ha, #Hv, #Hover⟩
    iframe; try iframe #
  · iintro ⟨⟨Hp, -⟩, ⟨Hf, -⟩, -, Ha, #Hv, #Hover⟩
    iframe; try iframe #
  · iintro ⟨⟨Hp, Hc, -⟩, ⟨Hf, -⟩, -, Ha, #Hv, #Hover⟩
    iframe; try iframe #

/-- The members' start bundles from their shares of program start's lists, member by member. -/
private theorem memberStartRes_of_lists_all (ms : List (GoString × MemberAddrs)) :
    ([∗list] x ∈ ms.flatMap (fun m => m.2.addrs), netAddrFree (GF := GF) x) ∗
      ([∗list] x ∈ ms.flatMap (fun m => m.2.addrs), http.proxyOk (GF := GF) x) ∗
      ([∗list] d ∈ ms.map (fun m => memberDataDir m.1), dataDirFresh (GF := GF) d) ∗
      ([∗list] d ∈ ms.map (fun m => memberDataDir m.1), memberAreasFresh (GF := GF) d) ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ startOver ⊢
      [∗list] m ∈ ms, memberStartRes m.1 m.2 := by
  induction ms with
  | nil => iintro -; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons m ms ih =>
    simp only [List.flatMap_cons, List.map_cons]
    iintro ⟨Ha, Hf, Hd, Hw, #Hv, #Hover⟩
    icases BigSepL.bigSepL_append.1 $$ Ha with ⟨Ha1, Ha2⟩
    icases BigSepL.bigSepL_append.1 $$ Hf with ⟨Hf1, Hf2⟩
    icases BigSepL.bigSepL_cons.1 $$ Hd with ⟨Hd1, Hd2⟩
    icases BigSepL.bigSepL_cons.1 $$ Hw with ⟨Hw1, Hw2⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ha1 Hf1 Hd1 Hw1]
    · iapply memberStartRes_of_lists
      iframe; try iframe #
    · iapply ih
      iframe; try iframe #

/-- **`memberStartRes_intro`** (L3, D2): program start's three lists (`startRights`': every address
of `As` free, with its HTTP protocol unregistered, and every directory of `Ds` fresh) and (wal-link P2)
the WAL area of every directory of `Ds` fresh (`WalAreas.lean`'s allocation) give the start
bundles of the members `ms` and the listen rights of the other addresses `Bs` (a cluster's bridges),
when the members' addresses and `Bs` are `As` up to order and the members' data directories are `Ds`
up to order, once the start is over (`startOver`, which adequacy gives after the program's initialization). The client
addresses' (and `Bs`') unregistered protocols are dropped. -/
theorem memberStartRes_intro (ms : List (GoString × MemberAddrs)) (Bs As Ds : List GoString)
    (hA : (ms.flatMap (fun m => m.2.addrs) ++ Bs).Perm As)
    (hD : (ms.map (fun m => memberDataDir m.1)).Perm Ds) :
    (([∗list] a ∈ As, netAddrFree (GF := GF) a) ∗ ([∗list] a ∈ As, http.proxyOk (GF := GF) a) ∗
        ([∗list] d ∈ Ds, dataDirFresh (GF := GF) d) ∗ ⌜EtcdVerifyOff (GF := GF)⌝) ∗
        ([∗list] d ∈ Ds, memberAreasFresh (GF := GF) d) ⊢
      startOver -∗ ([∗list] m ∈ ms, memberStartRes m.1 m.2) ∗ [∗list] b ∈ Bs, netAddrFree b := by
  iintro ⟨⟨Ha, Hf, Hd, #Hv⟩, Hw⟩ #Hover
  ihave Ha := (BigSepL.bigSepL_perm hA).2 $$ Ha
  ihave Hf := (BigSepL.bigSepL_perm hA).2 $$ Hf
  ihave Hd := (BigSepL.bigSepL_perm hD).2 $$ Hd
  ihave Hw := (BigSepL.bigSepL_perm hD).2 $$ Hw
  icases BigSepL.bigSepL_append.1 $$ Ha with ⟨Ha, Hb⟩
  icases BigSepL.bigSepL_append.1 $$ Hf with ⟨Hf, -⟩
  iframe Hb
  iapply memberStartRes_of_lists_all
  iframe; try iframe #

end startLaws

end etcdstart
end EtcdGrove
end Perennial
