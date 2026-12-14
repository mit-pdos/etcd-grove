// fs-newname: does a successful fsync/fdatasync of a newly created regular file make its name
// durable on the stock-ext4 configuration, with no fsync of its directory? (The Linux file extension's Fsync,
// GooseLang/Ext/Fs/Impl.lean; examples/osfs/semantics/meta_file_fsync.go.) Run on a filesystem of
// the stock-ext4 configuration under dm-log-writes (newname.sh), so that nreplay.py rebuilds the disk at every flush/FUA point
// and checks each crash image. Each call is printed as "OP name begin_ns end_ns err"; a
// dm-log-writes mark follows each returned call.
//
// Usage: newnameops ROOT SCENARIO [SLEEP_MS]
//
//	fsync      create f; write 64 KiB; fsync f (File.Sync)
//	fdatasync  create f; write 64 KiB; fdatasync f (syscall.Fdatasync, bbolt's)
//	empty      create f; fsync f (nothing written)
//	empty-fdatasync  create f; fdatasync f (nothing written: only the creation's i_datasync_tid)
//	newdir     mkdir d; create d/f; write 64 KiB; fsync d/f (neither directory synced)
//	nosync     create f; write 64 KiB; no sync (the control)
//
// SLEEP_MS between the calls (default 200). newname.sh mounts with commit=60 (which the stock-ext4 configuration allows), so
// that no periodic commit lands a call's transaction before the fsync does.
package main

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"strconv"
	"syscall"
	"time"
)

var t0 = time.Now()

func now() int64 { return time.Since(t0).Nanoseconds() }

// op runs one call, prints it, panics on an error, and marks the log after it returned.
func op(name string, f func() error) {
	b := now()
	err := f()
	e := now()
	fmt.Printf("OP %s %d %d %v\n", name, b, e, err)
	if err != nil {
		panic(fmt.Sprintf("%s: %v", name, err))
	}
	if lw := os.Getenv("LWMARK"); lw != "" {
		if err := exec.Command("dmsetup", "message", lw, "0", "mark", name).Run(); err != nil {
			panic("mark: " + err.Error())
		}
	}
}

// Data: 64 KiB (16 blocks, so that a torn data write would show).
func Data() []byte { return bytes.Repeat([]byte("newfdata"), 8192) }

func main() {
	root, sc := os.Args[1], os.Args[2]
	sleep := 200
	if len(os.Args) > 3 {
		sleep, _ = strconv.Atoi(os.Args[3])
	}
	pause := func() { time.Sleep(time.Duration(sleep) * time.Millisecond) }
	p := root + "/f"
	if sc == "newdir" {
		op("mkdir:d", func() error { return os.Mkdir(root+"/d", 0o755) })
		pause()
		p = root + "/d/f"
	}
	var f *os.File
	op("create:f", func() (err error) {
		f, err = os.OpenFile(p, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0o600)
		return
	})
	pause()
	if sc != "empty" && sc != "empty-fdatasync" {
		op("write:f", func() error { _, err := f.Write(Data()); return err })
		pause()
	}
	switch sc {
	case "fsync", "empty", "newdir":
		op("fsync:f", func() error { return f.Sync() })
	case "fdatasync", "empty-fdatasync":
		op("fsync:f", func() error { return syscall.Fdatasync(int(f.Fd())) })
	case "nosync":
	default:
		panic("unknown scenario " + sc)
	}
	pause()
	f.Close()
}
