//go:build linux

package semantics

import (
	"os"
)

// Every name in the roots' trees fits NAME_MAX at first start (environment
// assumption; 2026-12-12, #92, option 2a′ of the os-model gap 2(2), pending
// review by Upamanyu and E).
//
// Decision: when the program first starts, every entry of the roots' trees
// has a name of at most 255 bytes (NAME_MAX). The steps keep it so: every step
// that adds an entry (Open with O_CREAT, Mkdir, Rename) already has no success
// unless its path fits (PathFits, meta_path_too_long.go), and the new entry's
// name is that path's last component; the calls relative to a directory fd
// (Unlinkat, Rmdirat, Openat, meta_at_calls.go) add no entry. So every name a
// directory read returns (DirReadNext) fits, at every crash prefix too.
//
// Lean: GooseLang/Ext/Fs/Impl.lean: NamesFit (every entry's name fits),
// FsInit (its new conjunct NamesFit st.fs.treeDur), the semantics' initial
// local state (fs_semantics.initLocal). Untrusted consequences:
// GooseLang/Ext/Fs/Ghost.lean: FsTreeWf's field `fits` (NamesFit of the
// durable tree and OpNamesFit of every logged operation, so NamesFit of
// every replayed prefix), preserved by every step; the directory read's spec
// then gives PathFits of the name it returns, which IoCovers needs to cover
// os.RemoveAll's Unlinkat/Rmdirat/Openat of it (os.RemoveAll.specSubSNE).
//
// Excluded (under the assumption): a first start whose tree holds a name of
// 256 bytes or more. Allowed: every tree an ext4 file system of the stock-ext4 configuration holds.
// The model's steps are unchanged: this only narrows the initial states, so
// it claims less (an adequacy statement over FsInit covers fewer starts).
//
// Why: documented and measured.
//   - Documented (Linux v7.0 source): ext4 reads every directory entry it
//     returns or looks up as struct ext4_dir_entry_2 (fs/ext4/dir.c,
//     ext4_readdir; fs/ext4/namei.c, search_dir and ext4_match), whose
//     name_len is a __u8 (fs/ext4/ext4.h:2421-2424, with EXT4_NAME_LEN 255
//     at :2391; the comment above it: "the name_len field could never be
//     bigger than 255 chars"), whatever the image's features (the older
//     struct ext4_dir_entry, with a 16-bit name_len, is used only for the
//     htree root and the checksum tail, not for names). So no name the
//     program can read or name has more than 255 bytes, whoever wrote the
//     image.
//   - Measured (TestNamesFitAtFirstStart, in
//     env_names_fit_at_first_start_test.go): every system call that adds a
//     name (open O_CREAT, openat, mkdir, mkdirat, mkfifo, symlink, link,
//     linkat, rename, renameat2 with RENAME_NOREPLACE) fails with
//     ENAMETOOLONG on a 256-byte name and succeeds on a 255-byte one, and
//     getdents returns the 255-byte names whole. Passed on the stock-ext4 configuration on 2026-12-13
//     (Linux 7.0.0-1014-aws, x86-64, a mkfs.ext4-default loop image mounted
//     with the defaults, check.sh passing; go1.27.3): raw output
//     notes/axiom-review/fs-config/out/osmodel-v5-stock-ext4-run-2026-12-13-*.txt.
//     (First passed off the stock-ext4 configuration, on ext4 rw,noatime, Linux 7.3.5, 2026-12-12.)
//
// Client: os.RemoveAll.specSubSNE (Spec/os/RemoveAllNE.lean; proved in
// Proof/os/RemoveAllSubNE.lean), which wal.Create.specNE takes for the
// RemoveAll of a leftover dir.tmp (nested, after a crash in an earlier Create
// or a Discard); bootstrapNewWAL panics on Create's error
// (server/etcdserver/bootstrap.go:894-897).
func NamesFitAtFirstStart(dir string) {
	// Before the program starts, x.tmp holds entries the program did not
	// create (or a previous run did, before a crash).
	err := os.RemoveAll(dir + "/x.tmp")
	// Linux on the stock-ext4 configuration: every name under x.tmp has at most 255 bytes, so every
	// unlinkat/openat/rmdir of RemoveAll names one that fits, and with no
	// I/O error (NoIoErr) RemoveAll returns nil.
	// model: FsInit's NamesFit gives the same; without it, a name of 256
	// bytes or more under x.tmp would make NoIoErr cover none of its calls,
	// and RemoveAll might fail.
	_ = err
}
