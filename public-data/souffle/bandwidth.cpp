// How many bytes a second the memory gives: a[i] = b[i] + 3 c[i] over arrays far larger than the caches (the triad of J. McCalpin's STREAM), and reads
// at random places, for several numbers of threads. g++ -O3 -march=native -fopenmp bandwidth.cpp -o bandwidth; ./bandwidth 8 16 32
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <omp.h>
int main(int argc, char** argv) {
    const size_t n = size_t(1) << 28;    // 2 GiB each
    std::unique_ptr<double[]> a(new double[n]), b(new double[n]), c(new double[n]);
    auto now = [] { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); };
#pragma omp parallel for schedule(static)
    for (size_t i = 0; i < n; i++) a[i] = 0, b[i] = double(i), c[i] = 1;
    for (int k = 1; k < argc; k++) {
        omp_set_num_threads(atoi(argv[k]));
        double best = 1e9, sum = 0;
        for (int r = 0; r < 7; r++) {
            double t = now();
#pragma omp parallel for schedule(static)
            for (size_t i = 0; i < n; i++) a[i] = b[i] + 3 * c[i];
            best = std::min(best, now() - t);
        }
        const size_t looks = size_t(1) << 24;
        double t = now();
#pragma omp parallel reduction(+ : sum)
        {
            uint64_t x = 88172645463325252ull * (omp_get_thread_num() + 1);
            for (size_t i = 0; i < looks; i++) { x ^= x << 13, x ^= x >> 7, x ^= x << 17; x += uint64_t(b[x & (n - 1)]) & 1; }
            sum += double(x & 1);
        }
        t = now() - t;
        printf("%3d threads: triad %6.1f GB/s, random reads %5.0f ns each in a thread (%g)\n", atoi(argv[k]), 24.0 * n / best / 1e9, t / looks * 1e9, sum + a[n / 2] * 0);
    }
}
