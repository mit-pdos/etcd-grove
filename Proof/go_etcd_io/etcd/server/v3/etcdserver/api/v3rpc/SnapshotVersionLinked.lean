/- A storage version from semver.NewVersion fits the snapshot frame. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotCodecLinked
public import Proof.github_com.Masterminds.semver.v3.ParseLemmas

public import Proof.go_etcd_io.etcd.server.v3.storage.schema.ReadStorageVersion
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadStorageVersion
public import Proof.github_com.Masterminds.semver.v3.NewVersion
public import Proof.github_com.Masterminds.semver.v3.Version__String
public import Perennial.Proof.fmt.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

/-- The two optional fields lie in disjoint parts of an input of at most 256 bytes. -/
private theorem suffix_length [GooseExts] {s : GoString}
    {x : github_com.Masterminds.semver.v3.Version} (h : semver.parse s = some x) :
    x.pre'.length + x.metadata'.length ≤ 256 := by
  unfold semver.parse at h
  obtain ⟨⟨a, b, c, p, m⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  change p.length + m.length ≤ 256
  unfold semver.parseFields at hf
  split at hf
  · cases hf
  rename_i hl
  dsimp only at hf
  obtain ⟨-, he⟩ := semver.ite_some_none_eq_some hf
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, -, -, rfl, rfl⟩ := he
  generalize he : (if s.head? = some (W8 118) then s.tail else s) = t
  have ht : t.length ≤ 256 := by
    rw [← he]
    split
    · rw [List.length_tail]; omega
    omega
  have ha : (t.takeWhile (· ≠ W8 43)).length ≤ t.length :=
    (List.takeWhile_prefix _).length_le
  split <;> split <;> simp only [List.length_nil, List.length_drop] <;> omega

private theorem decimal_length (n : w64) :
    (_root_.Perennial.fmt.decimal (uint.Z n)).length ≤ 20 := by
  rw [_root_.Perennial.fmt.decimal_of_nonneg (by word)]
  apply _root_.Perennial.fmt.length_decimalNat_le _ _ (by decide)
  have := n.isLt
  simp only [uint.Z, Int.toNat_natCast]
  omega

private theorem ascii_decimal (n : w64) : asciiStr (_root_.Perennial.fmt.decimal (uint.Z n)) := by
  intro c hc
  exact Nat.lt_of_le_of_lt ((decDigits_decimal n).2 c hc).2 (by decide)

private theorem ascii_suffix {l : GoString} {sep : w8} (hs : sep.toNat < 128)
    (h : l = [] ∨ semver.identsOk l = true) :
    asciiStr (if l = [] then [] else [sep] ++ l) := by
  intro b hb
  split at hb
  · cases hb
  rename_i hne
  rcases List.mem_cons.mp hb with rfl | hb
  · exact hs
  rcases semver.mem_of_identsOk (h.resolve_left hne) hb with hi | rfl
  · simp only [semver.isIdentB, semver.isNumB, decide_eq_true_eq] at hi
    omega
  decide

private theorem ascii_join {a b : GoString} (ha : asciiStr a) (hb : asciiStr b) :
    asciiStr (a ++ b) := by
  intro c hc
  exact (List.mem_append.mp hc).elim (ha c) (hb c)

private theorem wire_utf8 {s : GoString} (ha : asciiStr s) :
    models_lab.pbcodec.utf8Valid s = true := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    rw [models_lab.pbcodec.utf8Valid.eq_def]
    simp only [ite_eq_left (ha b (List.mem_cons_self ..))]
    exact ih (fun c hc => ha c (List.mem_cons_of_mem _ hc))

/-- The parsed version is ASCII and fits alongside a full 32 KiB snapshot chunk.
The rendering can add missing minor or patch numbers, so we bound it separately. -/
theorem render_wire [GooseExts] {s : GoString} {x : github_com.Masterminds.semver.v3.Version}
    (h : semver.parse s = some x) :
    models_lab.pbcodec.utf8Valid (semver.render x) = true ∧
      72 + 32 * 1024 + EtcdPb.lenSize (semver.render x) < grpcMsgMax := by
  constructor
  · obtain ⟨hp, hm⟩ := semver.parse_wf h
    have hd : asciiStr go!"." := by
      intro c hc
      cases List.mem_singleton.mp hc
      decide
    apply wire_utf8
    unfold semver.render
    exact ascii_join (ascii_join (ascii_join (ascii_join (ascii_join
      (ascii_join (ascii_decimal _) hd) (ascii_decimal _)) hd) (ascii_decimal _))
      (ascii_suffix (sep := W8 45) (by decide) (hp.imp_right And.left)))
      (ascii_suffix (sep := W8 43) (by decide) hm)
  have hl : (semver.render x).length ≤ 320 := by
    have := suffix_length h
    have h1 := decimal_length x.major'
    have h2 := decimal_length x.minor'
    have h3 := decimal_length x.patch'
    unfold semver.render
    split <;> split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  have hlen := EtcdPb.lenSize_le_of _ hl
  have hv := varintSize_le_of_lt128 1 320 (by decide)
  have hroom : 72 + 32 * 1024 + (1 + 2 + 320) < grpcMsgMax := by decide
  omega

/-- This is a size and encoding condition. ReadStorageVersion happens
before Backend.Snapshot and need not observe the same database state. -/
def versionOk (v : GoString) : Prop :=
  models_lab.pbcodec.utf8Valid v = true ∧
    72 + 32 * 1024 + EtcdPb.lenSize v < grpcMsgMax

theorem empty_version : versionOk [] := by unfold versionOk; decide

theorem versionOk.chunk {ver : GoString} (h : versionOk ver) (bs : List w8)
    (hb : bs.length ≤ 32 * 1024) : 72 + bs.length + EtcdPb.lenSize ver < grpcMsgMax :=
  Nat.lt_of_le_of_lt (by omega) h.2

theorem versionOk.fits {ver : GoString} (h : versionOk ver) :
    72 + 32 * 1024 + EtcdPb.lenSize ver < 2 ^ 63 := Nat.lt_trans h.2 (by decide)

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [github_com.Masterminds.semver.v3.Assumptions]

/-- The absent or invalid case uses the empty string. In the other case
the caller retains the parsed version across the deferred read unlock. -/
theorem wp_readVersion [go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
    (rt : GoInterfaceOk) (RT : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        metaReadTxAny rt RT ∗ RT }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.ReadStorageVersion)) (Val #(GoInterface.ok rt)))
    {{ (v : Loc), RET #v; RT ∗ (⌜v = null ∧ versionOk []⌝ ∨
        ∃ (x : github_com.Masterminds.semver.v3.Version) (bs : GoString), v ↦□ x ∗ ⌜semver.parse bs = some x⌝) }} := by
  let P := fun v : Loc => (iprop(⌜v = null ∧ versionOk []⌝ ∨
        ∃ (x : github_com.Masterminds.semver.v3.Version) (bs : GoString), v ↦□ x ∗ ⌜semver.parse bs = some x⌝) : IProp GF)
  refine schema.ReadStorageVersion.wp_proofPost P
    (schema.UnsafeReadStorageVersion.wp_proofPost semver.NewVersion.wp_proof P ?_ ?_) rt RT
  · unfold P; ileft; ipureintro; exact ⟨rfl, empty_version⟩
  · intro v x s hs
    unfold P
    iintro Hx
    iright
    iexists x, s
    iframe Hx %hs

theorem wp_renderVersion (v : Loc) (x : github_com.Masterminds.semver.v3.Version)
    {bs : GoString} (hs : semver.parse bs = some x) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 ∗ v ↦□ x }}
      (App (Val (v @!! go.GoType.PointerType github_com.Masterminds.semver.v3.Version.ty @!! go!"String")) (Val #()))
    {{ RET #(semver.render x); v ↦□ x ∗ ⌜versionOk (semver.render x)⌝ }} := by
  iintro %Φ Hpre HΦ
  iapply semver.Version.String.wp_proof _root_.Perennial.bytes.Buffer.wp_Write
    _root_.Perennial.bytes.Buffer.wp_String _root_.Perennial.fmt.wp_Fprintf v DFrac.discard x $$ Hpre
  iintro !> Hx
  iapply HΦ
  iframe Hx
  ipureintro
  exact render_wire hs

end Perennial.EtcdGrove.backend.SnapshotPipe
