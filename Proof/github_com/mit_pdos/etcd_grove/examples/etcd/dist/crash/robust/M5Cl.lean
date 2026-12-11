/- Lean-first (no Rocq counterpart).

(M5, d4 hSC, 2026-12-11) scratch: the member's concrete data client.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.HSCFLent
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.KBnoneWitness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.DataClWitness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootRestartComp

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust
open backend storage

section m5
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- (M5, F9) **The member's unkeyed commit certificate**: some run's keyed certificate (`kbIC`). Read only through
`DataClF.at` (the carried payload's client), which no open steps: every open is at the run's key (`atK`, `ICk`). -/
def m5IC (L0 : GooseLocalGS etcdDistGF) (Dn S : backend.Data) : IProp etcdDistGF :=
  iprop(∃ c : bkImage.SrvCKey, bkImage.kbIC (hG := ⟨G, atCtx L0⟩) c Dn S)

/-- (M5, F9) **The member's unkeyed sync output**: some run's keyed output (`srvOutKc`). -/
def m5Out (L0 : GooseLocalGS etcdDistGF) (D : backend.Data) : IProp etcdDistGF :=
  iprop(∃ c : bkImage.SrvCKey, bkImage.srvOutKc (hG := ⟨G, atCtx L0⟩) c D)

/-- (M5, F9) **The member's data client** (`CompPKArgs.cl`): the lineage payload `kbRunClF` with the member's image
certificate `srvImageM C.γ` (the network's, P25: the snapshot directory and `Transport.Start` save under it). Built at
a generation `L0`; every field reads only the global ghost state, so the client is the same at every generation
(`m5Cl_gen`, `rfl`). -/
def m5Cl (L0 : GooseLocalGS etcdDistGF) (C : MemberCl) : DataClF etcdDistGF :=
  bkImage.kbRunClF (hG := ⟨G, atCtx L0⟩) (srvImageM (hG := ⟨G, atCtx L0⟩) C.γ)
    (bkImage.srvImageM_timelessW (hG := ⟨G, atCtx L0⟩) C.γ) (m5IC L0) (m5Out L0)

/-- (M5) **The member's client is the same at every generation**. -/
theorem m5Cl_gen (L0 L1 : GooseLocalGS etcdDistGF) (C : MemberCl) : m5Cl L0 C = m5Cl L1 C := rfl

/-- (M5, F10) **The client's pre-birth class is the pre-images** (`hPCi` = `btfPreCreate_of_eq _ (m5Cl_preCreate …)`). -/
theorem m5Cl_preCreate (L0 : GooseLocalGS etcdDistGF) (C : MemberCl) (γkb : GName) (κ : bkImage.SrvCKey) :
    ((m5Cl L0 C).atK γkb κ).C.preCreate = bkImage.bkPreImage := rfl

/-- (M5, F10) `hPCi` at the member's client, at any lineage and key. -/
theorem m5Cl_hPCi (L0 : GooseLocalGS etcdDistGF) (C : MemberCl) (γkb : GName) (κ : bkImage.SrvCKey) :
    ∀ D, bkImage.bkPreImage D → ((m5Cl L0 C).atK γkb κ).C.preCreate D :=
  btfPreCreate_of_eq _ (m5Cl_preCreate L0 C γkb κ)

/-- (M5, P25/3d) **The client's image certificate is the call's network one** at every generation `L` and every call
`γ = { C.γ with reg := r }` (the registry is not read by the certificate). -/
theorem m5Cl_img (L0 L : GooseLocalGS etcdDistGF) (C : MemberCl) (r : GName) :
    ∀ j D, (m5Cl L0 C).imgC j D = srvImageM (hG := ⟨G, atCtx L⟩) { C.γ with reg := r } j D :=
  fun _ _ => rfl

/-- (M5) the client's index reader is `metaIdxOf` (`dataClAt`'s second conjunct). -/
theorem m5Cl_idx (L0 : GooseLocalGS etcdDistGF) (C : MemberCl) :
    ∀ D, (m5Cl L0 C).idx D = uint.nat (bkImage.metaIdxOf D) := fun _ => rfl

/-- (M5, 3d/3a′) **The member's image rows at a restart** (`CompPKArgs.rows`): the empty storage registry at the
call's `γ.reg` (P-HSC 3a′, `hReg`) beside the rest `m5RowsR`. -/
def m5Rows (L : GooseLocalGS etcdDistGF) (RowsR : ImgRowsK etcdDistGF) : ImgRowsK etcdDistGF :=
  fun N n γ ρ id dd w => letI : MemStorReg etcdDistGF := ⟨γ.reg⟩; letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    iprop(memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗ RowsR N n γ ρ id dd w)

/-- (M5, 3d/3a) **The rest of the rows**: the call's raft names are the member's up to the registry (the tie `γ` vs
`C.γ` of P-HSC 3a, `memBootR.law`'s `ρ.rd.raft = ⟨{ C.γ with reg := r }, …⟩`) and the restart's inputs `Rin` (3a). -/
def m5RowsR (C : MemberCl) (Rin : ImgRowsK etcdDistGF) : ImgRowsK etcdDistGF :=
  fun N n γ ρ id dd w => iprop(⌜γ = { C.γ with reg := γ.reg }⌝ ∗ Rin N n γ ρ id dd w)

/-- (M5, P-HSC 3a′) **`hReg` at the member's rows**. -/
theorem m5Rows_hReg (L : GooseLocalGS etcdDistGF) (RowsR : ImgRowsK etcdDistGF) :
    ∀ N n γ ρ id dd w, m5Rows L RowsR N n γ ρ id dd w ⊢ (letI : MemStorReg etcdDistGF := ⟨γ.reg⟩;
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; memStorRegAuth (∅ : GMap Loc MemStorNamesRec)) ∗
      RowsR N n γ ρ id dd w :=
  fun _ _ _ _ _ _ _ => .rfl

/-- (M5, P-HSC 3d) **The image tie at `.crashed`, at the member's rows and client**. -/
theorem m5RowsR_hImg (L0 L : GooseLocalGS etcdDistGF) (C : MemberCl) (Rin : ImgRowsK etcdDistGF) :
    ∀ N n γ ρ id dd w, m5RowsR C Rin N n γ ρ id dd w ⊢
      ⌜(∀ j D, (m5Cl L0 C).imgC j D = srvImageM (hG := ⟨G, atCtx L⟩) γ j D) ∧
        ∀ D, (m5Cl L0 C).idx D = uint.nat (bkImage.metaIdxOf D)⌝ ∗ m5RowsR C Rin N n γ ρ id dd w := by
  intro N n γ ρ id dd w
  unfold m5RowsR
  iintro ⟨%hγ, H⟩
  isplitr
  · ipureintro
    refine ⟨fun j D => ?_, m5Cl_idx L0 C⟩
    rw [hγ]; exact m5Cl_img L0 L C γ.reg j D
  · iframe H; ipureintro; exact hγ

/-! ## 3a: the restart's inputs `Rin` (scratch; `ImgRowsK` at the stores' names, P-M5a) -/

/-- The run's key at the stores' names (`compKCtx`'s). -/
abbrev m5Key (cl : DataClF etcdDistGF) (C : MemberCl) (N : CompN) (n : CompRN etcdDistGF) : DataCl etcdDistGF :=
  cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)

/-- (M5, 3a) **The restart's inputs the `.crashed` dir lacks**, at the stores' names `(N, n)` and the image `w`. Each
conjunct is one `bootRestartS` reads and nothing in compK's `.crashed` dir holds or derives:
- the image rows at `w` (`compRestIAt`, `memBootR.law`'s input at `n.ρo = w.ρo`): `mvccImage`, `srvCIPair`, `rkCert`,
  the configuration's rows, the WAL's crash image against `w.S`;
- the data store's code side at `n.g` (`dataClientR`: the store, the state's half at `d` with `d.db = some w.D`, the
  birth, the backend file's claim, the view at `run false`), with the data store at the member's directory (`N.c.dd = dd`);
- the snapshot directory's restart prefix and the generation's take token at its boot floor (`snapDirPre`,
  `dataTakeFree n.g cn`, `cn ≤ idx w.D`) and the generation's birth mark `walBornG n.g.γbn`;
- the restart's directories `srvRestartDirs dd`;
- code's WAL phase is a saved WAL read as `w.σ`, at the member's id and WAL directory.
Not here, because they are derived in `compRCtr`'s proof: `dataRekeyAt` (`KBrekeyF` from the dir's floors and
`compRestIAt_img`), `dataOpenIn`/`dataKp` (tokens and saved predicates allocated there, the laws `dataKBStep_holds`),
`dataKBRev` (a law of the keyed payload), `isCluster` (`bootRestartS.kept_isCluster`). The credits, the two client
`bootIcLaw`s (F11), and the WAL catch-up rows (`brSlotAcc`, `brRecTie`, `walDanglingValid`) are not here either: they
are other rows. -/
def m5Rin (C : MemberCl) (cl : DataClF etcdDistGF) (L : GooseLocalGS etcdDistGF) : ImgRowsK etcdDistGF :=
  fun N n γ ρ id dd w => letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    iprop((∃ γm : GName, compRestIAt C id γm w.ρo w.σ w.D w.S) ∗
      (∃ (γt : GName) (d : DataAbs) (J i0 : Fs.Ino), ⌜d.db = some w.D ∧ N.c.dd = dd⌝ ∗
        isDataStore N.c (m5Key cl C N n) n.g γt ∗ ghostVar n.g.γa (1 : Qp).half d ∗ dataBorn N.c.γf ∗
        onFs (nameAtFQJ (config.backendPathOf dd) srvRowShare i0 J) ∗ dataView n.g (.run false, J, i0)) ∗
      (∃ cn : Nat, ⌜cn ≤ cl.idx w.D⌝ ∗
        snapDirPre (config.snapDirOf dd) N.c.γd (dataImgG N.c (m5Key cl C N n) n.g) (dataRmG N.c n.g) ∗
        dataTakeFree n.g cn) ∗
      walBornG n.g.γbn ∗ srvRestartDirs dd ∗
      ⌜w.ρo = n.ρo ∧ walRead n.o.Hs = some w.σ ∧ n.o.dr = false ∧ n.o.ic.1 = id ∧ n.a.dir = srvWalDirOf dd ∧
        ∃ (md : WalMeta) (c0 : StorContents) (H : List StorContents) (m : Nat), n.o.w = .made md (c0 :: H) m⌝)

/-- (M5, 3a, check) **`dataClientR` from `m5Rin`'s data conjunct** at a call whose directory is `dd`. -/
theorem m5Rin_clientR (C : MemberCl) (cl : DataClF etcdDistGF) (L : GooseLocalGS etcdDistGF) (N : CompN)
    (n : CompRN etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γt : GName) (d : DataAbs)
    (J i0 : Fs.Ino) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    isDataStore N.c (m5Key cl C N n) n.g γt ∗ ghostVar n.g.γa (1 : Qp).half d ∗ dataBorn N.c.γf ∗
        onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare i0 J) ∗ dataView n.g (.run false, J, i0) ⊢
      dataClientR cfg N.c (m5Key cl C N n) n.g γt d J i0 := by
  unfold dataClientR dataBkPath; exact .rfl

/-- (M5, 3a, check) **`bootRestartS`'s data-store premises from the rows and `compKCtx`**: at the member's client, the
call's `γ` the member's up to the registry, the store's snapshot location the member's: `dataClAt` (via 3d), the
store's directory and location. -/
theorem m5Rin_ties (L0 L : GooseLocalGS etcdDistGF) (C : MemberCl) (N : CompN) (n : CompRN etcdDistGF)
    (γ : SrvRaft) (id : w64) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γm : GName)
    (hγ : γ = { C.γ with reg := γ.reg }) (hsl : C.γ.snapLoc id = some N.c.γd) (hdd : N.c.dd = cfg.DataDir') :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    dataClAt (m5Key (m5Cl L0 C) C N n) γ γm ∧ N.c.dd = cfg.DataDir' ∧
      γ.snapLoc id = some N.c.γd := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  refine ⟨⟨fun j D => ?_, m5Cl_idx L0 C⟩, hdd, ?_⟩
  · rw [hγ]; exact m5Cl_img L0 L C γ.reg j D
  · rw [hγ]; exact hsl

/-- (M5, 3a, check) **The restart's first-open re-key from the rows' image and the dir's floors** (`bootRestartS`'s
`dataRekeyAt`, at any mask): the image rows give `□ bkImgAny` at `{ C.γ with reg := γm }` (`compRestIAt_img`), whose key is
the run's (`keyOf` reads raft's cluster and boot log only), and the dir's floors (`n.γq`'s lower bound at the image's
index, `n.γpf`/`n.γph` authorities at `0`) are `KBrekeyF`'s. -/
theorem m5_rekeyAt (L0 L : GooseLocalGS etcdDistGF) (C : MemberCl) (N : CompN) (n : CompRN etcdDistGF)
    (id : w64) (γm : GName) (σ : StorContents) (D : backend.Data) (S : RaftState) (E : CoPset) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    □ bkImage.bkImgAny { C.γ with reg := γm } n.ρo D ∗ monoNatLbOwn n.γq ((m5Cl L0 C).idx D) ∗
        monoNatAuthOwn n.γpf 1 0 ∗ monoNatAuthOwn n.γph 1 0 ⊢
      dataRekeyAt (m5Key (m5Cl L0 C) C N n) E D := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨#Hi, Hq, Hpf, Hph⟩
  unfold dataRekeyAt
  iintro HK
  ihave H := (m5Cl L0 C).KBrekeyF N.γkb { C.γ with reg := γm } n.ρo n.γq n.γpf n.γph D $$ [HK Hq Hpf Hph]
  · iframe HK Hq Hpf Hph; imodintro; iExactEq Hi; rfl
  imod H
  imodintro
  iExactEq H; rfl

/-- (M5, 3a (iii), scratch) **`dataKBRev` at the member's keyed client is refuted** by the run's stored-index floor
authority below the image's index: the move gives the payload at `Dj` (an image at `j ≠ 0`, so phase 2), whose born row
holds `monoNatLbOwn κ.q (idx Dj)`. At the revival the floor's authority is held at the backend's stored index `i < j`
(`memBootR.law` takes `monoNatAuthOwn n.γq 1 (idx ws.D)`; the open's batch lock keeps it, `metaTMR`'s `Q`). -/
theorem m5KBRev_refute (L0 L : GooseLocalGS etcdDistGF) (C : MemberCl) (N : CompN) (n : CompRN etcdDistGF)
    (D : backend.Data) (i b j : w64) (Dj Dl Dn : backend.Data) (x : Nat)
    (hj : uint.Z i < uint.Z j ∧ uint.Z b < uint.Z j)
    (hx : x < (m5Cl L0 C).idx Dj) (hn : (m5Cl L0 C).idx Dn ≤ (m5Cl L0 C).idx Dj) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    dataKBRev (m5Key (m5Cl L0 C) C N n) D i b ∗ (m5Cl L0 C).imgC j Dj ∗ (m5Key (m5Cl L0 C) C N n).KBc Dl Dn ∗
      monoNatAuthOwn n.γq 1 x ⊢ |==> False := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨#Hr, Hi, HK, Ha⟩
  iunfold dataKBRev at Hr
  ihave #Hm := Hr $$ %j %Dj %hj Hi
  iunfold dataKBRen at Hm
  iunfold kbRenB at Hm
  ihave H2 := Hm $$ %Dl %Dn %hn HK
  imod H2 with HK
  imodintro
  isimp only [m5Key, DataClF.atK, m5Cl, bkImage.kbRunClF, bkImage.kbRunK, bkImage.kbArm, bkImage.kbBorn] at HK
  icases HK with ⟨%γc, %p, %pf, -, -, -, -, HA⟩
  icases HA with (%h0 | ⟨-, (%h1 | ⟨%hp, -, -, Hlb⟩)⟩)
  · exfalso
    have := bkImage.kbIdx0_pre h0.2.2.1
    simp only [m5Cl, bkImage.kbRunClF] at hx; omega
  · exfalso
    have := bkImage.kbIdx0_boot h1.2.2.1
    simp only [m5Cl, bkImage.kbRunClF] at hx; omega
  icases monoNatLbOwn_valid n.γq 1 x _ $$ Ha Hlb with %hv
  ipureintro
  simp only [m5Cl, bkImage.kbRunClF] at hx
  omega

end m5
end Robust
end etcd_dist
end EtcdGrove
end Perennial
