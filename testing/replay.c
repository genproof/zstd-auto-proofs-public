/* Replays corpus files through LLVMFuzzerTestOneInput, without libFuzzer: the -O3 comparison without sanitizers, and
 * the coverage runs. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <dirent.h>
#include <string.h>
#include <sys/stat.h>
int LLVMFuzzerInitialize(int*, char***);
int LLVMFuzzerTestOneInput(const uint8_t*, size_t);
static unsigned long nfiles;
static void one(const char* path)
{
    FILE* f = fopen(path, "rb"); struct stat st; uint8_t* b;
    if (!f) return;
    fstat(fileno(f), &st);
    b = malloc(st.st_size + 1);
    if (fread(b, 1, st.st_size, f) != (size_t)st.st_size) { fclose(f); free(b); return; }
    fclose(f);
    if (getenv("REPLAY_NAMES")) { fprintf(stderr, "%s\n", path); }
    LLVMFuzzerTestOneInput(b, st.st_size);
    free(b); nfiles++;
}
int main(int ac, char** av)
{
    int i;
    LLVMFuzzerInitialize(&ac, &av);
    for (i = 1; i < ac; i++) {
        DIR* d = opendir(av[i]);
        if (!d) { one(av[i]); continue; }
        {   struct dirent* e; char p[4096];
            while ((e = readdir(d))) { if (e->d_name[0] == '.') continue; snprintf(p, sizeof p, "%s/%s", av[i], e->d_name); one(p); } closedir(d); }
    }
    printf("replayed %lu inputs, no difference\n", nfiles);
    return 0;
}
