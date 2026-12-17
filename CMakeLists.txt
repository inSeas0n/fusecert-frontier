cmake_minimum_required(VERSION 3.20)
project(fusecert_avx512 VERSION 1.0.0 LANGUAGES CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

set(FUSECERT_SIMD_ISA "PORTABLE" CACHE STRING "SIMD target: PORTABLE or AVX512")

add_library(fusecert_avx512 SHARED csrc/fusecert_avx512.cpp)
target_include_directories(fusecert_avx512 PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/csrc)
target_compile_definitions(fusecert_avx512 PRIVATE FUSECERT_BUILDING_DLL)

if(MSVC)
    target_compile_options(fusecert_avx512 PRIVATE /O2 /fp:precise /W3 /MT)
    if(FUSECERT_SIMD_ISA STREQUAL "AVX512")
        target_compile_options(fusecert_avx512 PRIVATE /arch:AVX512)
    endif()
else()
    target_compile_options(fusecert_avx512 PRIVATE -O2 -ffp-contract=off -Wall -Wextra)
    if(FUSECERT_SIMD_ISA STREQUAL "AVX512")
        target_compile_options(fusecert_avx512 PRIVATE -mavx512f)
    endif()
endif()
