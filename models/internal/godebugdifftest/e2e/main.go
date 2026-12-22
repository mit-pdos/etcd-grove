// Command e2e (written by the independent review of the model, 2026-12-22): starts itself with crafted and random raw
// environments and compares what net/url does under $GODEBUG with what the model of internal/godebug says. Run by run.sh.
package main

import (
	"fmt"
	"math/rand/v2"
	"net/http"
	"net/url"
	"os"
	"strconv"
	"strings"
	"syscall"
)

var choose bool

// the observable behaviour of net/url under the model's two values
func strict(v string) bool { return v != "0" }
func within(v string, n int) bool {
	d := n <= 10000
	if v == "" {
		return d
	}
	c, err := strconv.Atoi(v)
	if err != nil {
		return d
	}
	return c == 0 || n < c
}
func realStrict() bool { _, err := url.Parse("http://a:b:80/"); return err != nil }
func realWithin(n int) bool {
	_, err := url.ParseQuery(strings.Repeat("&", n-1))
	return err == nil
}
func child() {
	env, _ := syscall.Getenv("GODEBUG")
	vals := func(n string) (r []string) {
		choose = false
		r = append(r, modelSetting(env, n))
		choose = true
		return append(r, modelSetting(env, n))
	}
	ok := false
	for _, v := range vals("urlstrictcolons") {
		ok = ok || strict(v) == realStrict()
	}
	for _, n := range []int{1, 3, 5, 10000, 10001, 20000} {
		o := false
		for _, v := range vals("urlmaxqueryparams") {
			o = o || within(v, n) == realWithin(n)
		}
		ok = ok && o
	}
	if !ok {
		fmt.Printf("MISMATCH env=%q strict=%v\n", env, realStrict())
		os.Exit(3)
	}
	fmt.Printf("ok GODEBUG=%.60q strict=%v within20000=%v\n", env, realStrict(), realWithin(20000))
}
func panics(f func()) (r any) { defer func() { r = recover() }(); f(); return nil }
type named http.HandlerFunc
func (named) ServeHTTP(http.ResponseWriter, *http.Request) {}
type emb struct{ http.HandlerFunc }
func mux() {
	h := http.HandlerFunc(func(http.ResponseWriter, *http.Request) {})
	m := http.NewServeMux()
	fmt.Println("nil HandlerFunc:", panics(func() { m.Handle("/n", http.HandlerFunc(nil)) }))
	fmt.Println("nil iface:", panics(func() { m.Handle("/i", nil) }))
	fmt.Println("nonnil:", panics(func() { m.Handle("/a", h) }))
	fmt.Println("same func, 2nd pattern:", panics(func() { m.Handle("/b", h); m.Handle("/b/", h); m.Handle("/", h) }))
	var p *http.ServeMux
	fmt.Println("typed nil ptr:", panics(func() { m.Handle("/p", p) }))
	fmt.Println("nil value of another func type:", panics(func() { m.Handle("/q", named(nil)) }))
	fmt.Println("struct embedding nil HandlerFunc:", panics(func() { m.Handle("/r", emb{}) }))
}
func main() {
	if len(os.Args) > 1 {
		switch os.Args[1] {
		case "child":
			child()
		case "mux":
			mux()
		case "show":
			fmt.Printf("env=%q strict=%v within20000=%v\n", os.Getenv("GODEBUG"), realStrict(), realWithin(20000))
		case "setenv":
			fmt.Print(realStrict(), " -> ")
			os.Setenv("GODEBUG", "urlstrictcolons=0")
			fmt.Println(realStrict())
		}
		return
	}
	run := func(env []string) {
		pid, err := syscall.ForkExec(os.Args[0], []string{os.Args[0], "child"}, &syscall.ProcAttr{Env: env, Files: []uintptr{0, 1, 2}})
		if err != nil {
			panic(err)
		}
		var ws syscall.WaitStatus
		syscall.Wait4(pid, &ws, 0, nil)
		if ws.ExitStatus() != 0 {
			fmt.Printf("CHILD FAILED %v env=%q\n", ws, env)
		}
	}
	A, C := "GODEBUG=urlstrictcolons=0,urlmaxqueryparams=5", "GODEBUG=urlstrictcolons=1,urlmaxqueryparams=0"
	for _, e := range [][]string{{}, {A}, {A, C}, {C, A}, {"GODEBUG=", A}, {"GODEBUG", A}, {"=GODEBUG=x", A}, {"godebug=urlstrictcolons=0"}, {" GODEBUG=urlstrictcolons=0"}, {"", A},
		{"GODEBUG=\xff\xfe,urlstrictcolons=0\xff,urlmaxqueryparams=5"}, {"GODEBUG=urlstrictcolons=0#n"}, {"GODEBUG=urlstrictcolons=0#y"}, {"GODEBUG=urlstrictcolons=0#bad!"}, {"GODEBUG=urlmaxqueryparams=5#x1"},
		{"GODEBUG=" + strings.Repeat("a=b,", 20000) + "urlstrictcolons=0"}, {"GODEBUG=urlstrictcolons=0,urlstrictcolons"}, {"GODEBUG=urlmaxqueryparams=99999999999999999999"}, {"GODEBUG=urlmaxqueryparams=-1"}, {"GODEBUG=urlmaxqueryparams=+0"}} {
		run(e)
	}
	r := rand.New(rand.NewPCG(7, 9))
	pick := func(x ...string) string { return x[r.IntN(len(x))] }
	n := 3000
	null, _ := os.Create(os.Args[0] + ".out")
	run2 := func(env []string) bool {
		pid, err := syscall.ForkExec(os.Args[0], []string{os.Args[0], "child"}, &syscall.ProcAttr{Env: env, Files: []uintptr{0, null.Fd(), null.Fd()}})
		if err != nil {
			panic(err)
		}
		var ws syscall.WaitStatus
		syscall.Wait4(pid, &ws, 0, nil)
		return ws.ExitStatus() == 0
	}
	bad := 0
	for i := 0; i < n; i++ {
		var env []string
		for k := r.IntN(4); k > 0; k-- {
			s := pick("GODEBUG=", "GODEBUG=", "GODEBUG=", "GODEBUG", "X=")
			for j := r.IntN(5); j > 0; j-- {
				s += pick("urlstrictcolons", "urlmaxqueryparams", "z", "") + pick("=", "=", "==", "") + pick("0", "1", "4", "", "\xff", "15000") + pick("", "", "#y", "#n", "#0", "#q!1") + pick(",", ",", ",,")
			}
			env = append(env, s)
		}
		if !run2(env) {
			bad++
			fmt.Printf("BAD %q\n", env)
		}
	}
	fmt.Println("random launches", n, "bad", bad)
}

func modelSetting(env string, name string) string {
	end := len(env)
	eq := -1
	for i := end - 1; i >= -1; i-- {
		if i == -1 || env[i] == ',' {
			if eq >= 0 && env[i+1:eq] == name {
				arg := env[eq+1 : end]
				for j := 0; j < len(arg); j++ {
					if arg[j] == '#' {
						if choose {
							return ""
						}
						return arg[:j]
					}
				}
				return arg
			}
			eq = -1
			end = i
		} else if env[i] == '=' {
			eq = i
		}
	}
	return ""
}
