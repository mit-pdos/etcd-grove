//go:build linux

// Command truncgrow is the workload of notes/axiom-review/fs-config/trunc-grow.sh,
// the crash test of data_truncate_grow_whole_pages.go (the stock-ext4 configuration).
//
//	truncgrow grow FILE    the file synced at 16384 bytes, then forever, with no sync:
//	                       ftruncate it up a page at a time to 16384+4096*j
//	                       (j = 1..64, 10 ms apart), then back to 16384 (DB.grow's
//	                       page-aligned truncates, the sync left out so that the
//	                       journal's periodic commits catch every target)
//	truncgrow mixed FILE   the file synced at 16384 bytes, then forever, with no sync,
//	                       10 ms apart: append 3000 bytes twice (pwrite at the end,
//	                       delayed allocation), ftruncate 20007 (down), pwrite 100
//	                       bytes at 100 (in place), ftruncate 40961 (up), ftruncate
//	                       40961 (same size), append 5000 bytes, ftruncate 18000
//	                       (down), ftruncate 16384 (down). The sizes the model allows at a crash (crashSizes):
//	                       16384, [16384, 22384], 20007, 40961, [40961, 45961],
//	                       18000; before 37a88a324f any size in [16384, 45961]
//	truncgrow szcx FILE    S7r's workload (2026-11-29; /shared/tmp/s7r/szcx/main.go's
//	                       loop): the file synced at 16384 by fdatasync, then forever,
//	                       10 ms apart: append 6000 bytes at 16384, ftruncate 40961
//	                       (up, while the on-disk size lags), pwrite 100 bytes at 0,
//	                       ftruncate 20007 (down), pwrite 100 bytes at 30000 (past the
//	                       end after a truncate), ftruncate 16384, fdatasync. The
//	                       model's crash sizes: [16384, 30100] and 40961
//	truncgrow pwinfl FILE  a pwrite in flight (data_inflight_pwrite_size.go): the file
//	                       synced at 16384, then forever: one pwrite of 32 MiB at
//	                       16384 (one system call), while another goroutine calls
//	                       syncfs(2) every 2 ms, so that writeback moves the on-disk
//	                       size while the pwrite runs (as memory pressure may); then
//	                       ftruncate 16384, fdatasync. The model's crash sizes:
//	                       [16384, 16384+32 MiB]
//	truncgrow trinfl FILE  an ftruncate in flight (data_inflight_truncate_size.go): the
//	                       file written to S = 32 MiB+1234 and synced, then forever:
//	                       ftruncate 20007 (down: frees 8193 blocks, a long call),
//	                       ftruncate S (up), pwrite of S bytes at 0 (in place: the size
//	                       does not move), fdatasync. The model's crash sizes: S and
//	                       20007, nothing between
//	truncgrow bolt FILE    bbolt itself (NoSync = NoGrowSync = false, etcd's
//	                       options but InitialMmapSize): commits of 3000-byte
//	                       values forever, so DB.grow truncates the file up and
//	                       fsyncs, over and over; at 64 MiB the database is removed
//	                       and made again
//	truncgrow check FILE   after a crash: prints the file's size, and "aligned" or
//	                       "UNALIGNED"; with -bolt, also opens it with bbolt and
//	                       reads every key ("open-ok" or "OPEN-FAILED: err")
package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"syscall"

	"golang.org/x/sys/unix"
	"time"

	bolt "go.etcd.io/bbolt"
)

func must(err error) {
	if err != nil {
		panic(err)
	}
}

func grow(path string) {
	f, err := os.OpenFile(path, os.O_RDWR|os.O_CREATE, 0o644)
	must(err)
	must(f.Truncate(16384))
	must(f.Sync())
	for {
		for j := 1; j <= 64; j++ {
			must(f.Truncate(int64(16384 + 4096*j)))
			time.Sleep(10 * time.Millisecond)
		}
		must(f.Truncate(16384))
	}
}

func mixed(path string) {
	f, err := os.OpenFile(path, os.O_RDWR|os.O_CREATE, 0o644)
	must(err)
	must(f.Truncate(16384))
	must(f.Sync())
	buf := make([]byte, 5000)
	for i := range buf {
		buf[i] = byte(i)
	}
	pause := func() { time.Sleep(10 * time.Millisecond) }
	for {
		_, err = f.WriteAt(buf[:3000], 16384)
		must(err)
		pause()
		_, err = f.WriteAt(buf[:3000], 19384)
		must(err)
		pause()
		must(f.Truncate(20007))
		pause()
		_, err = f.WriteAt(buf[:100], 100)
		must(err)
		pause()
		must(f.Truncate(40961))
		pause()
		must(f.Truncate(40961))
		pause()
		_, err = f.WriteAt(buf, 40961)
		must(err)
		pause()
		must(f.Truncate(18000))
		pause()
		must(f.Truncate(16384))
		pause()
	}
}

func szcx(path string) {
	f, err := os.OpenFile(path, os.O_RDWR|os.O_CREATE, 0o644)
	must(err)
	must(f.Truncate(16384))
	must(f.Sync())
	buf := make([]byte, 6000)
	for i := range buf {
		buf[i] = byte(i) | 1
	}
	pause := func() { time.Sleep(10 * time.Millisecond) }
	for {
		_, err = f.WriteAt(buf, 16384)
		must(err)
		pause()
		must(f.Truncate(40961))
		pause()
		_, err = f.WriteAt(buf[:100], 0)
		must(err)
		pause()
		must(f.Truncate(20007))
		pause()
		_, err = f.WriteAt(buf[:100], 30000)
		must(err)
		pause()
		must(f.Truncate(16384))
		must(syscall.Fdatasync(int(f.Fd())))
		pause()
	}
}

// pwInflightLen is pwinfl's write: 32 MiB in one pwrite.
const pwInflightLen = 32 << 20

func pwInflight(path string) {
	f, err := os.OpenFile(path, os.O_RDWR|os.O_CREATE, 0o644)
	must(err)
	must(f.Truncate(16384))
	must(f.Sync())
	dir, err := os.Open(filepath.Dir(path))
	must(err)
	go func() {
		for {
			unix.Syncfs(int(dir.Fd()))
			time.Sleep(2 * time.Millisecond)
		}
	}()
	buf := make([]byte, pwInflightLen)
	for i := range buf {
		buf[i] = byte(i) | 1
	}
	for {
		_, err = f.WriteAt(buf, 16384)
		must(err)
		must(f.Truncate(16384))
		must(syscall.Fdatasync(int(f.Fd())))
	}
}

// trInflightSize is trinfl's large size S, not page-aligned.
const trInflightSize = 32<<20 + 1234

func trInflight(path string) {
	f, err := os.OpenFile(path, os.O_RDWR|os.O_CREATE, 0o644)
	must(err)
	buf := make([]byte, trInflightSize)
	for i := range buf {
		buf[i] = byte(i) | 1
	}
	_, err = f.WriteAt(buf, 0)
	must(err)
	must(syscall.Fdatasync(int(f.Fd())))
	for {
		must(f.Truncate(20007))
		must(f.Truncate(trInflightSize))
		_, err = f.WriteAt(buf, 0)
		must(err)
		must(syscall.Fdatasync(int(f.Fd())))
	}
}

func boltLoop(path string) {
	val := make([]byte, 3000)
	for gen := 0; ; gen++ {
		db, err := bolt.Open(path, 0o600, nil)
		must(err)
		for i := 0; ; i++ {
			must(db.Update(func(tx *bolt.Tx) error {
				b, err := tx.CreateBucketIfNotExists([]byte("k"))
				if err != nil {
					return err
				}
				val[0] = byte(i)
				return b.Put([]byte(strconv.Itoa(i)), val)
			}))
			if fi, err := os.Stat(path); err == nil && fi.Size() >= 64<<20 {
				break
			}
		}
		must(db.Close())
		must(os.Remove(path))
	}
}

func check(path string, withBolt bool) {
	fi, err := os.Stat(path)
	if err != nil {
		fmt.Println("absent")
		return
	}
	sz := fi.Size()
	al := "aligned"
	if sz%4096 != 0 {
		al = "UNALIGNED"
	}
	fmt.Printf("size %d %s", sz, al)
	if withBolt && sz > 0 {
		db, err := bolt.Open(path, 0o600, &bolt.Options{ReadOnly: true})
		if err != nil {
			fmt.Printf(" OPEN-FAILED: %v\n", err)
			return
		}
		n := 0
		err = db.View(func(tx *bolt.Tx) error {
			b := tx.Bucket([]byte("k"))
			if b == nil {
				return nil
			}
			return b.ForEach(func(k, v []byte) error { n++; return nil })
		})
		must(db.Close())
		if err != nil {
			fmt.Printf(" READ-FAILED: %v\n", err)
			return
		}
		fmt.Printf(" open-ok keys %d", n)
	}
	fmt.Println()
}

func main() {
	if len(os.Args) < 3 {
		fmt.Fprintln(os.Stderr, "usage: truncgrow grow|mixed|szcx|pwinfl|trinfl|bolt|check [-bolt] FILE")
		os.Exit(2)
	}
	switch os.Args[1] {
	case "grow":
		grow(os.Args[2])
	case "mixed":
		mixed(os.Args[2])
	case "szcx":
		szcx(os.Args[2])
	case "pwinfl":
		pwInflight(os.Args[2])
	case "trinfl":
		trInflight(os.Args[2])
	case "bolt":
		boltLoop(os.Args[2])
	case "check":
		if os.Args[2] == "-bolt" {
			check(os.Args[3], true)
		} else {
			check(os.Args[2], false)
		}
	default:
		os.Exit(2)
	}
}
