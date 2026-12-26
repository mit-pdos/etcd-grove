package main

// Each case is the program that refutes a statement stronger than the one asked for.
import (
	"fmt"
	"net/http"
	"runtime"
	"slices"

	"github.com/prometheus/client_golang/prometheus"
	"github.com/prometheus/client_golang/prometheus/promhttp"
)

func try(name string, f func()) {
	defer func() { fmt.Printf("%-34s panic=%v\n", name, recover()) }()
	f()
}

func main() {
	a := runtime.GOMAXPROCS(1)
	b := runtime.GOMAXPROCS(0)
	fmt.Println("GOMAXPROCS(1) then (0):", a, b, " NumCPU:", runtime.NumCPU())
	s := []string{"a", "a", "b"}
	t := slices.Compact(s)
	fmt.Printf("Compact: result %q, the argument afterwards %q\n", t, s)
	try("pattern registered twice", func() {
		m := http.NewServeMux()
		m.HandleFunc("/debug/vars", func(http.ResponseWriter, *http.Request) {})
		m.HandleFunc("/debug/vars", func(http.ResponseWriter, *http.Request) {})
	})
	try("nil handler function", func() { http.NewServeMux().HandleFunc("/debug/vars", nil) })
	prometheus.MustRegister(prometheus.NewGauge(prometheus.GaugeOpts{Name: "promhttp_metric_handler_requests_total", Help: "x"}))
	try("promhttp.Handler, name taken", func() { promhttp.Handler() })
}
